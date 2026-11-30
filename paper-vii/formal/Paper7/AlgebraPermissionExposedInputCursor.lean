import Paper7.AlgebraPermissionExposedArityTest
import Paper7.WordMultiTapeCuboidReadOnly

/-! A forward table reconstructs each true row start of the existing
compact variable-width clause file. A candidate inspects only the
actual preceding row start and its arity bits. -/
namespace Paper7.PermissionExposedInputCursor
open DefinitionalCNF PermissionIndexedFile PermissionExposedInputFile PermissionExposedArityTest PermissionExposedPackingFormula
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

def skip (B w:ℕ):=1+w*(B+2)
def skipT (B:Term d) (w:ℕ):=(Term.constant 1).plus ((Term.constant w).times (B.plus (.constant 2)))
def site (L i j:ℕ):=Cuboid.index L 1 (L+1) i 0 j
def loc (L i j:Term d):=Cuboid.operand L (.constant 1) (L.plus (.constant 1)) i (.constant 0) j
def ref_ {n:ℕ} (F:CNF (Fin n)) (m:ℤ→Bool):ℤ→Bool:=let L:=(write F).length
  Cuboid.view m L 1 (L+1) (fun i _ j=>decide (j=start F i))
def previous (B L i j:Term d) (w:ℕ):Formula d:=let s:=skipT B w;let old:=j.minus s
  .branch (s.minus j) (.constant 0)
    (Formula.binary (· && ·) (.bit (loc L (i.minus (.constant 1)) old)) (formula w old)) (.fixed false)
def choices (B L i j:Term d):Formula d:=Formula.oneOf ((List.finRange 4).map (fun w=>previous B L i j w.val))
def body (B L i j:Term d):Formula d:=
  .branch i (.constant 0) (eqF j (((Term.constant 3).times B).plus (.constant 1))) (choices B L i j)

theorem skipped (B:Term d) (w:ℕ) (v:Fin d→ℕ):(skipT B w).eval v=skip (B.eval v) w:=by
  simp only [skipT,skip,Term.plus,Term.times_value,Term.eval,Bin.eval]
theorem located (L i j:Term d) (v:Fin d→ℕ):(loc L i j).eval v=site (L.eval v) (i.eval v) (j.eval v):=by
  simp only [loc,Cuboid.operand_value,site,Term.plus,Term.eval,Bin.eval]
theorem on_cell {n:ℕ} (F:CNF (Fin n)) (m:ℤ→Bool) (i j:ℕ) (hj:j≤(write F).length):
    ref_ F m (site (write F).length i j)=decide (j=start F i):=
  Cuboid.view_cell m (write F).length 1 ((write F).length+1) (fun c _ s=>decide (s=start F c)) i 0 j (by decide) (by omega)
theorem on_source {n:ℕ} (F:CNF (Fin n)) (m:ℤ→Bool):agree (write F).length m (ref_ F m):=
  Cuboid.view_before m (write F).length 1 ((write F).length+1) (fun c _ s=>decide (s=start F c))

theorem header_at {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (w:ℕ) (fit:start F c.val+w<(write F).length):
    headerOK (ref_ F (NativeBinary.memory (write F))) (start F c.val) w ↔ w=F[c].length:=by
  rw [←actual F c w];unfold headerOK
  constructor <;> intro v t h
  · rw [on_source F (NativeBinary.memory (write F)) _ (by omega)];exact v _ h
  · rw [←on_source F (NativeBinary.memory (write F)) _ (by omega)];exact v _ h

theorem earlier {n:ℕ} (F:CNF (Fin n)) (c:Fin F.length) (j w:ℕ) (hj:j≤(write F).length)
    (B L i addr:Term d) (v:Fin d→ℕ) (bb:B.eval v=width n F.length) (ll:L.eval v=(write F).length)
    (ii:i.eval v=c.val+1) (jj:addr.eval v=j):
    Means (previous B L i addr w) v (ref_ F (NativeBinary.memory (write F))) (site (write F).length (c.val+1) j)
      (j=start F (c.val+1) ∧ w=F[c].length):=by
  let s:=skip (width n F.length) w;let z:=j-s;let N:=(write F).length
  let dst:=site N (c.val+1) j;let m:=ref_ F (NativeBinary.memory (write F))
  have sv:(skipT B w).eval v=s:=by rw [skipped,bb]
  have old:(addr.minus (skipT B w)).eval v=z:=by change addr.eval v-(skipT B w).eval v=z;rw [jj,sv]
  have inc:1+w≤s:=by unfold s skip;nlinarith only [Nat.zero_le (w*(width n F.length)),Nat.zero_le w]
  have previous_:(loc L (i.minus (.constant 1)) (addr.minus (skipT B w))).eval v=site N c.val z:=by
    rw [located,old,ll];change site N (i.eval v-1) z=site N c.val z;rw [ii,Nat.add_sub_cancel]
  by_cases ok:s≤j
  · apply PermissionExposedPackingFormula.if_true _ _ _ _ (by change (skipT B w).eval v-addr.eval v=0;omega)
    have inside:z≤N:=by dsimp [z,N] at *;omega
    have first_:Means (.bit (loc L (i.minus (.constant 1)) (addr.minus (skipT B w)))) v m dst (z=start F c.val):=by
      apply read_
      · rw [previous_];exact Cuboid.before_next N 1 (N+1) c.val 0 z 0 j (by decide) (by omega)
      · rw [previous_,show m (site N c.val z)=_ from on_cell F _ _ _ inside,decide_eq_true_eq]
    have zs:z+w<N:=by dsimp [z,N] at *;omega
    have base:N≤dst:=by unfold dst site Cuboid.index;omega
    have ar:=checked w (addr.minus (skipT B w)) v m dst (by rw [old];omega)
    apply equal (both _ _ first_ ar)
    rw [old]
    constructor
    · rintro ⟨at_,bit⟩
      have used:w=F[c].length:=(header_at F c w (at_ ▸ zs)).mp (at_ ▸ bit)
      refine ⟨?_,used⟩;rw [start_next]
      change j-(1+w*(width n F.length+2))=start F c.val at at_
      change 1+w*(width n F.length+2)≤j at ok
      rw [←used];omega
    · rintro ⟨at_,used⟩
      rw [start_next,←used] at at_
      have src:z=start F c.val:=by dsimp [z,s,skip];omega
      exact ⟨src,src.symm ▸ (header_at F c w (src ▸ zs)).mpr used⟩
  · apply PermissionExposedPackingFormula.if_false _ _ _ _ (by change (skipT B w).eval v-addr.eval v≠0;omega)
    apply equal (no ..);constructor
    · simp
    · rintro ⟨at_,used⟩;rw [start_next,←used] at at_
      change ¬1+w*(width n F.length+2)≤j at ok;omega

#print axioms earlier
end Paper7.PermissionExposedInputCursor
