import Paper7.DegreeThreePlaneGridCode

/-! The numerical drawing table follows an actual named XOR step.
All retained endpoints and labels are checked by the model relation,
and all fourteen newly registered endpoint pairs are the literal ones. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open XorGraph
open scoped Classical
variable {L:Type}
def newSrc (C:Code L) (a b:ℕ):Fin 14→ℕ:=
  ![C.src a,C.n+6,C.src b,C.n+1,C.n+0,C.n+1,C.n+2,C.n+2,C.n+3,C.n+4,C.n+5,C.n+5,C.n+6,C.n+7]
def newDst (C:Code L) (a b:ℕ):Fin 14→ℕ:=
  ![C.n+0,C.dst a,C.n+7,C.dst b,C.n+1,C.n+3,C.n+0,C.n+4,C.n+2,C.n+5,C.n+3,C.n+7,C.n+4,C.n+6]
def xorCode (C:Code L) (a b:L):Code L where
  n:=C.n+8
  m:=C.m+14
  src:=extend C.src C.m (newSrc C (C.mark a) (C.mark b))
  dst:=extend C.dst C.m (newDst C (C.mark a) (C.mark b))
  active u:=if u<C.m then C.active u && decide (u≠C.mark a) && decide (u≠C.mark b) else decide (u<C.m+14)
  mark l:=if C.mark l=C.mark a then C.m+7 else if C.mark l=C.mark b then C.m+10 else C.mark l

variable {W:Wired L} {C:Code L} (R:View W C) (p:Wired.Pair L)
def xorView:View (W.step p) (xorCode C p.val.1 p.val.2) where
  v:=appended C.n R.v
  e:=appended C.m (fun r:XorGraph.Retained (W.signal p.val.1) (W.signal p.val.2)=>R.e r.val)
  v_inj:=injective R.v_inj R.v_lt
  v_lt:=bounded R.v_lt
  e_inj:=injective (R.e_inj.comp Subtype.val_injective) (fun r=>R.e_lt r.val)
  e_lt:=bounded (fun r=>R.e_lt r.val)
  live z:=by
    rcases z with r|j
    · have a:R.e r.val≠C.mark p.val.1:=fun eq=>r.property.1 (R.e_inj (eq.trans (R.mark _)))
      have b:R.e r.val≠C.mark p.val.2:=fun eq=>r.property.2 (R.e_inj (eq.trans (R.mark _)))
      change (if R.e r.val<C.m then _ else _)=true
      rw [if_pos (R.e_lt r.val)]
      change (C.active (R.e r.val) && decide (R.e r.val≠C.mark p.val.1) && decide (R.e r.val≠C.mark p.val.2))=true
      rw [R.live,decide_eq_true a,decide_eq_true b];rfl
    · change (if C.m+j.val<C.m then _ else decide (C.m+j.val<C.m+14))=true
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
  mark l:=by
    change (if C.mark l=C.mark p.val.1 then _ else if C.mark l=C.mark p.val.2 then _ else _)=
      appended C.m (fun r=>R.e r.val) (XorGraph.transport (W.signal p.val.1) (W.signal p.val.2) (W.signal l))
    rw [R.mark l,R.mark p.val.1,R.mark p.val.2]
    unfold XorGraph.transport
    simp only [R.e_inj.eq_iff];split_ifs <;>rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.xorView
