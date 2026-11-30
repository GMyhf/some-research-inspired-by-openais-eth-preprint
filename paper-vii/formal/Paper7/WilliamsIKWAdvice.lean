import Paper7.WilliamsIKWUniversal

noncomputable section
namespace Paper7.WilliamsIKW.Universal
open WilliamsHierarchy CircuitLanguages CircuitEncoding NativeDfsControl NativeDfsControl.Files ReductionLanguages Filter
def head (p:WilliamsHierarchy.Program) (ad:Word):Word:=Files.pair p.file (Files.pair ad [])
theorem input (p:WilliamsHierarchy.Program) (ad x:Word):head p ad++x=Files.pair p.file (Files.pair ad x):=by
  simp [head,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]
theorem bound (p:WilliamsHierarchy.Program) (c:ℕ) (ad:Word) (n:ℕ) (short:ad.length≤c*(n+1)):
    (head p ad).length+n+1≤(2*p.file.length+2*c+3)*(n+1):=by
  simp only [head,NativeDfsLeaf.Product.pair_size,List.length_nil,Nat.add_zero]
  nlinarith [Nat.zero_le (p.file.length*n)]
theorem fixed_word (H:Word) (x:Fin n→Bool):
    Fields.word (H++List.ofFn x)=⟨H.length+n,Fin.append H.get x⟩:=by
  apply Eq.trans _ (Fields.word_bits ⟨_,Fin.append H.get x⟩)
  apply congrArg Fields.word
  change H++List.ofFn x=List.ofFn (Fin.append H.get x)
  rw [List.ofFn_fin_append,List.ofFn_get]
theorem single_power (collapse:smallCircuits):∃d:ℕ,∀p:WilliamsHierarchy.Program,∀c:ℕ,∀ᶠn:ℕ in atTop,
    ∀ad:Word,ad.length≤c*(n+1)→∃C:Circuit (Fin n),C.gates≤(n+1)^d ∧ ∀x:Fin n→Bool,
      let arg:=Files.pair ad (List.ofFn x)
      let tape:=Files.pair p.file arg
      C.eval x=true↔p.acceptsWithin (Fields.word arg) (2^(tape.length+1)):=by
  obtain ⟨L,ne,read⟩:=complete_universal;obtain ⟨A,d,small⟩:=collapse L (ne_nexp L ne)
  refine ⟨d+2,?_⟩;intro p c
  let s:=2*p.file.length+2*c+3;let B:=s+A*s^d
  filter_upwards [eventually_ge_atTop B] with n large;intro ad short
  let H:=head p ad;let m:=H.length+n
  have cost:m+1≤s*(n+1):=bound p c ad n short
  obtain ⟨D,price,correct⟩:=small m
  let C:=CircuitWilliams.restrictInstance H.get D
  have share:C.gates=H.length+D.gates:=(CircuitWilliams.restricted H.get D).1
  have pow1:(n+1)≤(n+1)^(d+1):=by
    rw [pow_succ];exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  have pow2:(n+1)^d≤(n+1)^(d+1):=Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
  have head_:H.length≤s*(n+1):=(Nat.le_add_right ..).trans ((Nat.le_succ m).trans cost)
  have paid:D.gates≤(A*s^d)*(n+1)^d:=by
    have h:=price.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left cost d))
    rwa [mul_pow,←Nat.mul_assoc] at h
  have cap:C.gates≤B*(n+1)^(d+1):=by
    rw [share,show B=s+A*s^d from rfl,Nat.add_mul]
    exact Nat.add_le_add (head_.trans (Nat.mul_le_mul_left s pow1)) (paid.trans (Nat.mul_le_mul_left _ pow2))
  refine ⟨C,cap.trans ?_,?_⟩
  · calc B*(n+1)^(d+1)≤(n+1)*(n+1)^(d+1):=Nat.mul_le_mul_right _ (large.trans (Nat.le_succ n))
         _=(n+1)^(d+2):=(pow_succ' (n+1) (d+1)).symm
  · intro x;dsimp only
    have full:Fields.word (Files.pair p.file (Files.pair ad (List.ofFn x)))=⟨m,Fin.append H.get x⟩:=
      (congrArg Fields.word (input p ad (List.ofFn x)).symm).trans (fixed_word H x)
    have relation:=read p (Files.pair ad (List.ofFn x))
    have val: C.eval x=D.eval (Fin.append H.get x):=(CircuitWilliams.restricted H.get D).2 x
    exact (iff_of_eq (congrArg (·=true) val)).trans ((correct _).trans
      ((iff_of_eq (congrArg L full.symm)).trans relation))
end Paper7.WilliamsIKW.Universal
#print axioms Paper7.WilliamsIKW.Universal.single_power
