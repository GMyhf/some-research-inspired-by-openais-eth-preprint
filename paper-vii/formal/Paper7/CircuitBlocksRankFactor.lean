import Paper7.CircuitBlocksChannels
import Mathlib.Data.Nat.Lattice

/-! Separation through a common field on full boxes and on joint promises.
A rank factorization is built from the actual column range. -/

namespace Paper7.CircuitBlocks.Channels
open Matrix
open scoped BigOperators Matrix

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y]

def Separated (M : Matrix X Y F) (d : ℕ) :=
  ∃ (L : Matrix X (Fin d) F) (R : Matrix (Fin d) Y F),M=L*R

omit [Fintype X] [Fintype Y] in
private theorem factor_basis (M : Matrix X Y F) (S : Submodule F (X→F)) {d : ℕ}
    (B : Module.Basis (Fin d) F S) (col : Y→S) (coordinates : ∀x y,(col y).val x=M x y) :
    Separated M d := by
  classical
  let L : Matrix X (Fin d) F := fun x i => (B i).val x
  let R : Matrix (Fin d) Y F := fun i y => B.repr (col y) i
  refine ⟨L,R,?_⟩
  ext x y
  let ev : S→ₗ[F]F := (LinearMap.proj x).comp S.subtype
  have h := congrArg ev (B.sum_repr (col y))
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [←coordinates,Matrix.mul_apply]
  exact (h.symm.trans (Finset.sum_congr rfl (fun i _ => mul_comm _ _)))

theorem split_rank (M : Matrix X Y F) : Separated M M.rank := by
  classical
  let S := Submodule.span F (Set.range M.col)
  let col (y : Y) : S := ⟨M.col y,Submodule.subset_span ⟨y,rfl⟩⟩
  rw [M.rank_eq_finrank_span_cols]
  exact factor_basis M S (Module.finBasis F S) col (fun _ _ => rfl)

omit [Fintype X] in
theorem rank_min {M : Matrix X Y F} {d : ℕ} (h : Separated M d) : M.rank≤d := by
  obtain ⟨L,R,rfl⟩ := h
  simpa using (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width

def Agrees (P : X→Y→Prop) (K M : Matrix X Y F) := ∀x y,P x y→M x y=K x y

def ranks (P : X→Y→Prop) (K : Matrix X Y F) : Set ℕ :=
  {k | ∃M,Agrees P K M ∧ M.rank=k}

noncomputable def promiseRank (P : X→Y→Prop) (K : Matrix X Y F) := sInf (ranks P K)

theorem promise_min (P : X→Y→Prop) (K : Matrix X Y F) :
    (∃M,Agrees P K M ∧ Separated M (promiseRank P K)) ∧
    ∀M d,Agrees P K M→Separated M d→promiseRank P K≤d := by
  have member : K.rank∈ranks P K := ⟨K,fun _ _ _ => rfl,rfl⟩
  obtain ⟨M,agree,rk⟩ := Nat.sInf_mem (show (ranks P K).Nonempty from ⟨_,member⟩)
  exact ⟨⟨M,agree,by change Separated M (sInf (ranks P K)); rw [←rk]; exact split_rank M⟩,fun A _ matchA sep =>
    (Nat.sInf_le (s:=ranks P K) (show A.rank∈ranks P K from ⟨A,matchA,rfl⟩)).trans (rank_min sep)⟩

end Paper7.CircuitBlocks.Channels
#print axioms Paper7.CircuitBlocks.Channels.split_rank
#print axioms Paper7.CircuitBlocks.Channels.promise_min
