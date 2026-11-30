import Paper7.CircuitLanguageScratchMap
import Paper7.NativeDfsPolynomialFiles

/-! Lifting a genuine polynomial ordinary transducer to a long record
stream costs one polynomial in the maximum individual record size per
record. This uses the actual loading, copy-out, scratch erasure, and
final rewind of the fixed ordinary batch machine. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapeBatch
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl NativeDfsControl.Files
open Scratch.Map

theorem measure {J : Type} (f g : J→Word) (T : J→ℕ) (xs : List J) (L H U : ℕ)
    (input : ∀x∈xs,(f x).length≤L) (output_ : ∀x∈xs,(g x).length≤H) (time_ : ∀x∈xs,T x≤U) :
    spent f g T xs+(media g xs).length+2≤xs.length*(7*L+6*U+4*H+15)+2 := by
  induction xs with
  | nil=>simp [spent,media,records]
  | cons x xs ih=>
    have in_:=input x (by simp)
    have out_:=output_ x (by simp)
    have use:=time_ x (by simp)
    have tail_:=ih (fun i hi=>input i (List.mem_cons_of_mem _ hi))
      (fun i hi=>output_ i (List.mem_cons_of_mem _ hi)) (fun i hi=>time_ i (List.mem_cons_of_mem _ hi))
    change charge _ _ _+spent f g T xs+(record (g x)++media g xs).length+2≤_
    rw [List.length_cons,Nat.succ_mul xs.length]
    simp only [record,List.length_append,pairs_size,List.length_singleton,charge]
    omega

theorem physical {J : Type} (f g : J→Word) (local_ : Prints f g) :
    ∃ D:Decider,∃o:Fin D.k,∃K e:ℕ,∀ (xs:List J) (L:ℕ), (∀x∈xs,(f x).length≤L) →
    let price:=xs.length*(K*(L+1)^e)+2
    ∃t≤price,FileCall.Returns D o (Fields.word (media f xs)) (Fields.word (media g xs)) t price := by
  obtain ⟨Jm,p,A,a,exec⟩:=local_.computes
  let T:=fun v:J=>A*((f v).length+1)^a
  let cap:=fun L=>A*(L+1)^a
  let amount:=fun L=>7*L+6*cap L+4*(L+cap L)+15
  have poly : PolyBound amount := by
    dsimp only [amount,cap]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,e,bill⟩:=poly
  refine ⟨device Jm p,output Jm p,K,e,?_⟩
  intro xs L inputs
  have valid (i : J) (_:i∈xs) : Valid Jm p f g T i := by
    obtain ⟨t,fee,ok⟩:=exec i
    exact ⟨t,fee,ok.1,ok.2.1,ok.2.2.1⟩
  have clocks (i : J) (hi : i∈xs) : T i≤cap L := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ (inputs i hi)) a)
  have outputs (i : J) (hi : i∈xs) : (g i).length≤L+cap L := by
    obtain ⟨t,fee,ok⟩:=exec i
    exact (returned_length ok).trans (Nat.add_le_add (inputs i hi) (fee.trans (clocks i hi)))
  obtain ⟨t,fee,state⟩:=executes Jm p xs f g T valid
  have total := (measure f g T xs L (L+cap L) (cap L) inputs outputs clocks).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left xs.length (bill L)) 2)
  exact ⟨t,fee.trans total,space_mono (FileCall.from_clock _ _ _ _ t state) (fee.trans total)⟩

end Paper7.NormalBarrier.SparseWalshCI.TapeBatch
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapeBatch.physical

