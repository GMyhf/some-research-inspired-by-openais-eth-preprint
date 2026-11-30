import Paper7.CircuitBlocksRankFactor
import Paper7.FiniteThreshold
import Mathlib.Data.Nat.Log

/-! A supplied rank factorization is contracted through an actually
decoded binary word. Out-of-range index words contribute zero. -/

namespace Paper7.CircuitBlocks.Channels
open FiniteThreshold
open scoped Matrix BigOperators

def validIndex (d : ℕ) (s : State (Nat.clog 2 d)) := number s<d

def transmitted {R : Type} [Zero R] {d : ℕ} (v : Fin d→R) (s : State (Nat.clog 2 d)) : R :=
  if h : number s<d then v ⟨number s,h⟩ else 0

def indexEquiv (d : ℕ) : {s : State (Nat.clog 2 d) // validIndex d s} ≃ Fin d where
  toFun s := ⟨number s.val,s.property⟩
  invFun j :=
    ⟨digits _ j.val,by change number (digits _ j.val)<d
                       rw [number_digits _ _ (j.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) d))]
                       exact j.isLt⟩
  left_inv s := Subtype.ext (number_injective _ (number_digits _ _ (number_lt s.val)))
  right_inv j := Fin.ext (number_digits _ _ (j.isLt.trans_le (Nat.le_pow_clog (by decide : 1<2) d)))

theorem transmitted_sum {R : Type} [Semiring R] (d : ℕ) (u v : Fin d→R) :
    (∑s:State (Nat.clog 2 d),transmitted u s*transmitted v s)=∑j,u j*v j := by
  classical
  let f (s : State (Nat.clog 2 d)) := transmitted u s*transmitted v s
  change (∑s,f s)=_
  rw [←Fintype.sum_subtype_add_sum_subtype (validIndex d) f]
  have bad : (∑s : {i : State (Nat.clog 2 d) // ¬validIndex d i},f s.val)=0 :=
    Finset.sum_eq_zero (fun s _ => by
      have neg : ¬number s.val<d := s.property
      simp [f,transmitted,neg])
  rw [bad,add_zero,←Equiv.sum_comp (indexEquiv d) (fun j => u j*v j)]
  apply Finset.sum_congr rfl
  intro s _
  have ok : number s.val<d := s.property
  simp [f,transmitted,ok,indexEquiv]

theorem binary_factor {F X Y : Type} [Field F] {d : ℕ} (M : Matrix X Y F)
    (L : Matrix X (Fin d) F) (R : Matrix (Fin d) Y F) (factor : M=L*R) (x : X) (y : Y) :
    M x y=∑s:State (Nat.clog 2 d),transmitted (L x) s*transmitted (fun j => R j y) s := by
  rw [factor,Matrix.mul_apply,transmitted_sum]

end Paper7.CircuitBlocks.Channels
#print axioms Paper7.CircuitBlocks.Channels.binary_factor
