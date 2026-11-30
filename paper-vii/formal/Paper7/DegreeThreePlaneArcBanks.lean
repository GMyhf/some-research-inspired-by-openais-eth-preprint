import Paper7.DegreeThreePlanePhaseRails

/-! Exact endpoints for all arc slots of the split and XOR file
operations, including their still-addressable old rows. The port
parameters below are the endpoints read from the pre-update graph. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank
open PlaneCross Trace
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
abbrev Arc:=ℕ×ℕ
def ends (C:Code L) (slot:ℕ):Arc:=(C.src slot,C.dst slot)
def splitEnds (n:ℕ) (x:Arc):Fin 4→Arc:=![(x.1,n),(n,n+1),(n,n+1),(n+1,x.2)]
def xorEnds (n:ℕ) (a b:Arc):Fin 14→Arc:=
  ![(a.1,n),(n+6,a.2),(b.1,n+7),(n+1,b.2),(n,n+1),(n+1,n+3),(n+2,n),
    (n+2,n+4),(n+3,n+2),(n+4,n+5),(n+5,n+3),(n+5,n+7),(n+6,n+4),(n+7,n+6)]

theorem split_old (C:Code L) (l:L) (e:ℕ) (old:e<C.m):ends (diamondCode C l) e=ends C e:=by
  apply Prod.ext <;>exact extend_old _ _ _ _ old
theorem split_new (C:Code L) (l:L) (r:Fin 4):ends (diamondCode C l) (C.m+r.val)=splitEnds C.n (ends C (C.mark l)) r:=by
  unfold ends;change (extend _ _ _ _,extend _ _ _ _)=_;rw [extend_new,extend_new];fin_cases r <;>rfl
theorem link_old (C:Code L) (a b:L) (e:ℕ) (old:e<C.m):ends (xorCode C a b) e=ends C e:=by
  apply Prod.ext <;>exact extend_old _ _ _ _ old
theorem link_new (C:Code L) (a b:L) (r:Fin 14):
    ends (xorCode C a b) (C.m+r.val)=xorEnds C.n (ends C (C.mark a)) (ends C (C.mark b)) r:=by
  unfold ends;change (extend _ _ _ _,extend _ _ _ _)=_;rw [extend_new,extend_new];fin_cases r <;>rfl

theorem deck_vertices (C:Code L) (tr:ℕ→L) (k:ℕ):(deckCode C tr k).n=C.n+2*k:=by
  induction k with
  | zero=>simp [deckCode]
  | succ k ih=>change (deckCode C tr k).n+2=_;rw [ih];omega
theorem line_vertices (C:Code L) (ps:List (Wired.Pair L)):(compileCode C ps).n=C.n+8*ps.length:=by
  induction ps generalizing C with
  | nil=>rfl
  | cons p ps ih=>rw [compileCode,ih];change C.n+8+8*ps.length=_;rw [List.length_cons];omega

theorem deck_old (C:Code L) (tr:ℕ→L) (k e:ℕ) (bound:e<C.m):ends (deckCode C tr k) e=ends C e:=by
  induction k with
  | zero=>rfl
  | succ k ih=>exact (split_old _ _ _ (by rw [deck_slots];omega)).trans ih
theorem line_old (C:Code L) (ps:List (Wired.Pair L)) (e:ℕ) (bound:e<C.m):ends (compileCode C ps) e=ends C e:=by
  induction ps generalizing C with
  | nil=>rfl
  | cons p ps ih=>
    apply (ih (xorCode C p.val.1 p.val.2) (by change e<C.m+14;omega)).trans
    exact link_old C _ _ _ bound

theorem deck_new (R:View W C) (tr:ℕ→L) (k i:ℕ) (within:i<k) (f:Fresh tr k) (r:Fin 4):
    ends (deckCode C tr k) (C.m+4*i+r.val)=splitEnds (C.n+2*i) (ends C (C.mark (tr i))) r:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases same:i=k
    · subst i
      have h:=split_new (deckCode C tr k) (Series.keep k (tr k)) r
      rw [deck_slots,deck_vertices,deck_keep R tr _ k (f k (by omega)),deck_old _ _ _ _ (mark_lt R _)] at h
      exact h
    · have cap:C.m+4*i+r.val<(deckCode C tr k).m:=by rw [deck_slots];have:=r.isLt;omega
      exact (split_old _ _ _ cap).trans (ih (by omega) (f.small (by omega)))

theorem deck_clear (R:View W C) (tr:ℕ→L) (k e:ℕ) (bound:e<C.m) (f:Fresh tr k)
    (alive:(deckCode C tr k).active e=true):C.active e=true ∧ ∀i<k,e≠C.mark (tr i):=by
  induction k with
  | zero=>exact ⟨alive,fun _ h=>by omega⟩
  | succ k ih=>
    have cap:e<(deckCode C tr k).m:=by rw [deck_slots];omega
    change (if e<(deckCode C tr k).m then _ else _)=true at alive
    rw [if_pos cap] at alive
    simp only [Bool.and_eq_true] at alive
    obtain ⟨earlier,free⟩:=alive
    rw [deck_keep R tr _ k (f k (by omega))] at free
    obtain ⟨on_,prev⟩:=ih (f.small (by omega)) earlier
    refine ⟨on_,fun j hj=>?_⟩
    by_cases eq:j=k
    · subst j;exact of_decide_eq_true free
    · exact prev _ (by omega)

theorem line_clear (C:Code L) (ps:List (Wired.Pair L)) (e:ℕ) (bound:e<C.m)
    (alive:(compileCode C ps).active e=true):C.active e=true ∧ ∀t∈coordinates C ps,e≠t.1 ∧ e≠t.2:=by
  induction ps generalizing C with
  | nil=>exact ⟨alive,fun _ h=>by cases h⟩
  | cons p ps ih=>
    obtain ⟨here,rest⟩:=ih (xorCode C p.val.1 p.val.2) (by change e<C.m+14;omega) alive
    change (if e<C.m then _ else _)=true at here
    rw [if_pos bound] at here
    simp only [Bool.and_eq_true] at here
    obtain ⟨⟨on_,w⟩,v⟩:=here
    refine ⟨on_,fun t ht=>?_⟩
    rcases List.mem_cons.mp ht with eq|h
    · subst t;exact ⟨of_decide_eq_true w,of_decide_eq_true v⟩
    · exact rest t h
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank.deck_new
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.ArcBank.line_clear
