import Paper7.QuadraticVerifierPhysicalLinear

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

theorem lin_cell (R : Poly n) (i : Fin n):Tape.atCell R (1+i.val)=Tape.bit (R.l i):=by simp [Tape.atCell,i.isLt]

theorem addresses (n j : ℕ) (within:j<polyCells n):j=0 ∨ (∃i : Fin n,j=1+i.val) ∨ ∃c : Col n,j=Tape.quadAddr c.1 c.2:=by
  by_cases z:j=0
  · exact Or.inl z
  by_cases lin_:j-1<n
  · exact Or.inr (Or.inl ⟨⟨j-1,lin_⟩,by simp;omega⟩)
  let a:=j-1-n
  have cap:a<n*n:=by dsimp [a];unfold polyCells at within;omega
  have pos:0<n:=by
    by_contra! bad
    have no:n=0:=by omega
    rw [no,Nat.zero_mul] at cap
    exact Nat.not_lt_zero _ cap
  let i:Fin n:=⟨a/n,(Nat.div_lt_iff_lt_mul pos).mpr cap⟩
  let b:Fin n:=⟨a%n,Nat.mod_lt _ pos⟩
  have sum:a/n*n+a%n=a:=Nat.div_add_mod' a n
  refine Or.inr (Or.inr ⟨(i,b),?_⟩)
  change j=1+n+a/n*n+a%n;dsimp only [a] at sum ⊢;omega

theorem at_iff (R : Poly n) (j : ℕ) (within:j<polyCells n):Tape.atCell R j=true ↔
    (j=0 ∧ Tape.bit R.c=true) ∨ (∃i : Fin n,j=1+i.val ∧ Tape.bit (R.l i)=true) ∨
      ∃p : Col n,j=Tape.quadAddr p.1 p.2 ∧ Tape.bit (R.q p.1 p.2)=true:=by
  constructor
  · intro h;rcases addresses n j within with z|⟨i,eq⟩|⟨c,eq⟩
    · subst j;exact Or.inl ⟨rfl,by simpa only [Tape.atCell,if_pos rfl] using h⟩
    · subst j;exact Or.inr (Or.inl ⟨i,rfl,(lin_cell R i) ▸ h⟩)
    · subst j;exact Or.inr (Or.inr ⟨c,rfl,(Tape.at_quad R c.1 c.2) ▸ h⟩)
  · rintro (⟨rfl,h⟩|⟨i,rfl,h⟩|⟨c,rfl,h⟩)
    · simpa only [Tape.atCell,if_pos rfl] using h
    · rwa [lin_cell]
    · rwa [Tape.at_quad]

def serialize (N j : Term k) (c : Formula k) (lin_ : Formula (k+1)) (quad_ : Formula (k+2)):Formula k:=
  let C:=whenEq j (.constant 0) c (.fixed false)
  let L:=Formula.any N (whenEq j.up ((.constant 1 : Term (k+1)).plus (last k)) lin_ (.fixed false))
  let Q:=pairs N (whenEq j.up.up (cell N.up.up (last k).up (last (k+1))) quad_ (.fixed false))
  binary Bool.or C (binary Bool.or L Q)

theorem serialized (N j : Term k) (C : Formula k) (L : Formula (k+1)) (Q : Formula (k+2))
    (v : Fin k→ℕ) (m : ℤ→Bool) (dst : ℕ) (R : Poly n) (dim:N.eval v=n) (within:j.eval v<polyCells n)
    (cv:C.Yields v m dst (Tape.bit R.c))
    (lv:∀i : Fin n,L.Yields (CounterCode.Stmt.Emitter.extend v i.val) m dst (Tape.bit (R.l i)))
    (qv:∀a b : Fin n,Q.Yields (CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v a.val) b.val) m dst (Tape.bit (R.q a b))):
    (serialize N j C L Q).Yields v m dst (Tape.atCell R (j.eval v)):=by
  let P:=fun i : Fin n=>if j.eval v=1+i.val then Tape.bit (R.l i) else false
  let W:=fun p : Col n=>if j.eval v=Tape.quadAddr p.1 p.2 then Tape.bit (R.q p.1 p.2) else false
  have c:=lift_eq j (.constant 0) _ _ cv (fixed_yields false v m dst)
  have lin_:=bounded N _ v m dst n P dim (fun i=>by
    let V:=CounterCode.Stmt.Emitter.extend v i.val
    have eq:=lift_eq j.up ((.constant 1 : Term (k+1)).plus (last k)) L (.fixed false) (lv i) (fixed_yields false V m dst)
    simpa only [P,Term.lifted,Term.plus,Term.eval,Bin.eval,last_value] using eq)
  have quad_:=pair_value N _ v m dst n W dim (fun a b=>by
    let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v a.val) b.val
    have eq:=lift_eq j.up.up (cell N.up.up (last k).up (last (k+1))) Q (.fixed false) (qv a b) (fixed_yields false V m dst)
    simpa only [W,Term.lifted,cell_eval,last_value,dim,Tape.quadAddr] using eq)
  have both:=binary_results Bool.or _ _ c (binary_results Bool.or _ _ lin_ quad_)
  refine ⟨both.1,both.2.trans ?_⟩;apply Bool.eq_iff_iff.mpr
  simp [P,W,Term.eval,at_iff R _ within]

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.serialized

