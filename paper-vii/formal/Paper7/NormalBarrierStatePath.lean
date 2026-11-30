import Paper7.NormalBarrierCodes
import Paper7.NormalBarrierMinimax
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.Basic

/-! The bit-state path for multiplication in a characteristic-two
extension. All 2^b states occur in the path sum. The e true states
use the specified field basis, and excess bit patterns have zero rows
and columns. -/

noncomputable section
namespace Paper7.NormalBarrier.StatePath
open scoped BigOperators
open Module

abbrev Bit := ZMod 2
abbrev State (b:ℕ) := Fin b→Bool
variable {K:Type*} [Field K] [Algebra Bit K] {e b:ℕ}

def number (b:ℕ) : State b≃Fin (2^b) :=
  Equiv.ofBijective (fun s => ⟨Isolation.digits s,Isolation.digits_lt s⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Isolation.digits_injective b (congrArg Fin.val h),by simp [State]⟩)

def split (room:e≤2^b) : State b≃Fin e⊕Fin (2^b-e) :=
  (number b).trans ((finCongr (show 2^b=e+(2^b-e) by omega)).trans finSumFinEquiv.symm)

def basisValue (B:Basis (Fin e) Bit K) (room:e≤2^b) (s:State b) : K :=
  Sum.elim B (fun _ => 0) (split room s)

def coefficient (B:Basis (Fin e) Bit K) (room:e≤2^b) (v:K) (s:State b) : Bit :=
  Sum.elim (B.repr v) (fun _ => 0) (split room s)

theorem rebuild (B:Basis (Fin e) Bit K) (room:e≤2^b) (v:K) :
    ∑s:State b,coefficient B room v s • basisValue B room s=v := by
  unfold coefficient basisValue
  rw [(split room).sum_comp (fun t => Sum.elim (B.repr v) (fun _ => (0:Bit)) t • Sum.elim B (fun _ => (0:K)) t)]
  simp [Fintype.sum_sum_type,B.sum_repr]

def entry (B:Basis (Fin e) Bit K) (room:e≤2^b) (a:K) (input output:State b) : Bit :=
  coefficient B room (a*basisValue B room input) output

def path (B:Basis (Fin e) Bit K) (room:e≤2^b) (outBit:K→ₗ[Bit]Bit) : List K→State b→Bit
  | [],s => outBit (basisValue B room s)
  | a::xs,s => ∑o:State b,entry B room a s o*path B room outBit xs o

theorem path_eval (B:Basis (Fin e) Bit K) (room:e≤2^b) (outBit:K→ₗ[Bit]Bit) (xs:List K) (s:State b) :
    path B room outBit xs s=outBit (xs.prod*basisValue B room s) := by
  induction xs generalizing s with
  | nil => simp [path]
  | cons a xs ih =>
    simp only [path,ih,entry,List.prod_cons]
    have rep := congrArg (fun v:K => outBit (xs.prod*v)) (rebuild B room (a*basisValue B room s))
    simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul] at rep
    exact rep.trans (by congr 1; ring)

def term (B:Basis (Fin e) Bit K) (room:e≤2^b) (outBit:K→ₗ[Bit]Bit) :
    (xs:List K)→State b→(Fin xs.length→State b)→Bit
  | [],s,_ => outBit (basisValue B room s)
  | a::xs,s,tail => entry B room a s (tail (0:Fin (xs.length+1)))*term B room outBit xs (tail (0:Fin (xs.length+1))) (fun i => tail i.succ)

theorem full_path (B:Basis (Fin e) Bit K) (room:e≤2^b) (outBit:K→ₗ[Bit]Bit) (xs:List K) (s:State b) :
    ∑tail:Fin xs.length→State b,term B room outBit xs s tail=path B room outBit xs s := by
  induction xs generalizing s with
  | nil => simp [path,term]
  | cons a xs ih =>
    change (∑tail:Fin (xs.length+1)→State b,term B room outBit (a::xs) s tail)=_
    rw [Minimax.word_sum xs.length]
    simp only [term,Fin.cons_zero,Fin.cons_succ,path,←Finset.mul_sum,ih]

def initial (room:e≤2^b) (unitIndex:Fin e) := (split room).symm (.inl unitIndex)

theorem pinned_path (B:Basis (Fin e) Bit K) (room:e≤2^b) (unitIndex:Fin e) (one:B unitIndex=1)
    (outBit:K→ₗ[Bit]Bit) (xs:List K) :
    (∑tail:Fin xs.length→State b,term B room outBit xs (initial room unitIndex) tail)=outBit xs.prod := by
  rw [full_path,path_eval]
  simp [initial,basisValue,one]

end Paper7.NormalBarrier.StatePath

#print axioms Paper7.NormalBarrier.StatePath.pinned_path
