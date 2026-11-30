import Paper7.CircuitRaceFilePrimitives
import Paper7.CircuitLanguageScratchMap

/-! One fixed ordinary machine applies a polynomial file operation
to an arbitrary input list. The list length is part of the input, not
part of the machine, and every round has polynomial workspace. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
namespace MapFiles
open Scratch.Map

theorem media_size (f:α→Word) (xs:List α):
    (media f xs).length=(xs.map (fun x=>2*(f x).length+1)).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    change (record (f x)++media f xs).length=_
    rw [List.length_append,ih]
    simp only [record,List.length_append,pairs_size,List.length_cons,List.length_nil,List.map_cons,List.sum_cons]

theorem sum_bound (xs:List α) (f:α→ℕ) (B:ℕ) (each:∀x∈xs,f x≤B):
    (xs.map f).sum≤xs.length*B:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have first:=each x (List.mem_cons_self ..)
    have rest:=ih (fun y hy=>each y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem media_bound (f:α→Word) (xs:List α) (B:ℕ) (each:∀x∈xs,(f x).length≤B):
    (media f xs).length≤xs.length*(2*B+1):=by
  rw [media_size];exact sum_bound xs _ _ (fun x hx=>by have:=each x hx;omega)

theorem media_inputs (f:α→Word) (xs:List α):
    xs.length≤(media f xs).length ∧ ∀x∈xs,(f x).length≤(media f xs).length:=by
  induction xs with
  | nil=>simp [media,records]
  | cons x xs ih=>
    have size:(media f (x::xs)).length=2*(f x).length+1+(media f xs).length:=by
      rw [media_size,List.map_cons,List.sum_cons,←media_size]
    refine ⟨by rw [size,List.length_cons];omega,?_⟩
    intro y hy;rw [size]
    rcases List.mem_cons.mp hy with eq|mem
    · subst y;omega
    · have :=ih.2 y mem;omega

theorem computes_map {α:Type} (f g:α→Word) (op:Computes f g):
    Computes (media f) (media g):=by
  obtain ⟨D,o,A,e,call⟩:=op
  let T:=fun n=>A*(n+1)^e
  let price:=fun n=>n*(9*n+8*T n+14)+n*(2*(n+T n)+1)+2
  have polynomial:PolyBound price:=by
    dsimp only [price,T]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,pay⟩:=polynomial
  refine ⟨device D o,output D o,K,d,?_⟩
  intro xs
  let n:=(media f xs).length
  have input:=media_inputs f xs
  have calls (x:α) (hx:x∈xs):∃t≤T n,FileCall.Returns D o (Fields.word (f x)) (Fields.word (g x)) t (T n):=by
    obtain ⟨t,ht,done⟩:=call x
    have bound:A*((f x).length+1)^e≤T n:=Nat.mul_le_mul_left A
      (Nat.pow_le_pow_left (Nat.add_le_add_right (input.2 x hx) 1) e)
    exact ⟨t,ht.trans bound,space_mono done bound⟩
  have sizes (x:α) (hx:x∈xs):(g x).length≤n+T n:=by
    obtain ⟨t,ht,done⟩:=calls x hx
    have len:=returned_length done;have src:=input.2 x hx;omega
  have valid:∀x∈xs,Valid D o f g (fun _=>T n) x:=by
    intro x hx;obtain ⟨t,ht,done⟩:=calls x hx
    exact ⟨t,ht,done.1,done.2.1,done.2.2.1⟩
  obtain ⟨t,ht,done⟩:=executes D o xs f g (fun _=>T n) valid
  have cost:spent f g (fun _=>T n) xs≤n*(9*n+8*T n+14):=by
    apply (sum_bound xs _ _ (fun x hx=>?_)).trans
      (Nat.mul_le_mul_right _ input.1)
    dsimp only [charge]
    have src:=input.2 x hx;have dst:=sizes x hx;omega
  have output_size:(media g xs).length≤n*(2*(n+T n)+1):=
    (media_bound g xs (n+T n) sizes).trans (Nat.mul_le_mul_right _ input.1)
  have total:t≤K*(n+1)^d:= (show t≤price n by dsimp only [price];omega).trans (pay n)
  exact ⟨t,total,space_mono (FileCall.from_clock _ _ _ _ t done) total⟩

end MapFiles
end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.MapFiles.computes_map
