import Paper7.DegreeThreePlaneGridCode

/-! Stable numerical slots for the two new vertices and four possible
directed arcs of an actual crossbar split. The selected edge disappears;
all other edges keep their endpoints and numerical addresses. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open PlaneCross
open scoped Classical
variable {L:Type}
def diaSrc (C:Code L) (a:ℕ):Fin 4→ℕ:=![C.src a,C.n,C.n,C.n+1]
def diaDst (C:Code L) (a:ℕ):Fin 4→ℕ:=![C.n,C.n+1,C.n+1,C.dst a]
def diamondCode (C:Code L) (l:L):Code (L⊕Bool) where
  n:=C.n+2
  m:=C.m+4
  src:=extend C.src C.m (diaSrc C (C.mark l))
  dst:=extend C.dst C.m (diaDst C (C.mark l))
  active u:=if u<C.m then C.active u && decide (u≠C.mark l) else decide (u<C.m+4)
  mark:=Sum.elim (fun t=>if C.mark t=C.mark l then C.m else C.mark t) (fun b=>C.m+(if b then 1 else 2))
variable {W:Wired L} {C:Code L} (R:View W C) (l:L)
def diamondView:View (DiamondWiring.split W l) (diamondCode C l) where
  v:=appended C.n R.v
  e:=appended C.m (fun r:Diamond.Kept (W.signal l)=>R.e r.val)
  v_inj:=injective R.v_inj R.v_lt
  v_lt:=bounded R.v_lt
  e_inj:=injective (R.e_inj.comp Subtype.val_injective) (fun r=>R.e_lt r.val)
  e_lt:=bounded (fun r=>R.e_lt r.val)
  live z:=by
    rcases z with r|j
    · have a:R.e r.val≠C.mark l:=fun eq=>r.property (R.e_inj (eq.trans (R.mark _)))
      change (if R.e r.val<C.m then _ else _)=true
      rw [if_pos (R.e_lt r.val)]
      change (C.active (R.e r.val) && decide (R.e r.val≠C.mark l))=true
      rw [R.live,decide_eq_true a];rfl
    · change (if C.m+j.val<C.m then _ else decide (C.m+j.val<C.m+4))=true
      rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right ..))];exact decide_eq_true (Nat.add_lt_add_left j.isLt _)
  src z:=by
    rcases z with r|j
    · exact (extend_old _ _ _ _ (R.e_lt r.val)).trans (R.src _)
    · change extend _ _ _ (C.m+j.val)=_
      rw [extend_new]
      fin_cases j <;>first |exact (congrArg C.src (R.mark _)).trans (R.src _)|rfl
  dst z:=by
    rcases z with r|j
    · exact (extend_old _ _ _ _ (R.e_lt r.val)).trans (R.dst _)
    · change extend _ _ _ (C.m+j.val)=_
      rw [extend_new]
      fin_cases j <;>first |exact (congrArg C.dst (R.mark _)).trans (R.dst _)|rfl
  mark x:=by
    rcases x with x|b
    · change (if C.mark x=C.mark l then _ else _)=appended C.m (fun r=>R.e r.val) (Diamond.encode (W.signal l) (W.signal x))
      rw [R.mark x,R.mark l];unfold Diamond.encode
      simp only [R.e_inj.eq_iff];split_ifs <;>rfl
    · cases b <;>rfl

def deckCode (C:Code L) (track:ℕ→L):(k:ℕ)→Code (Series.Labels L k)
  | 0=>C
  | k+1=>diamondCode (deckCode C track k) (Series.keep k (track k))
def deckView {W:Wired L} {C:Code L} (R:View W C) (track:ℕ→L):(k:ℕ)→
    View (Series.deck W track k) (deckCode C track k)
  | 0=>R
  | k+1=>diamondView (deckView R track k) _
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.deckView
