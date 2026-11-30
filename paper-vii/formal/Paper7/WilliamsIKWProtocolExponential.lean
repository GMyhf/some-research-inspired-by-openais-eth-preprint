import Paper7.WilliamsIKWUniversal

/-! A fixed universal NE language can evaluate a charged exponential-time
bit computation on every legal public request. Its entire guessed suffix
is available as a length allowance; the actual result is independent of
every guessed bit. A nonuniform circuit is obtained only after this
ordinary computation has been installed. -/
noncomputable section
namespace Paper7.WilliamsIKW.Exponential
open WilliamsHierarchy WilliamsCertificate CircuitLanguages ReductionLanguages NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers MainUniform.SparseLogic
variable {α : Type} {s : α→Files.Word} {k : α→ℕ} {P : α→Prop}
def bill (s : α→Files.Word) (k : α→ℕ) (a : α) := (s a).length+2^(k a)
def padded (s : α→Files.Word) (k : α→ℕ) (a : α) := Files.pair (tally (2^(k a))) (s a)

theorem language (room : ∀a,k a≤(s a).length+1)
    (paid : WorkTape.Priced (bill s k) s (fun x=>[truth (P x)])) :
    ∃L : Language, NE L ∧ ∀a, L (Fields.word (s a)) ↔ P a := by
  let X := (a:α)×(Fin (2^((s a).length+1))→Bool)
  let tape := fun x:X=>disk (s x.1) (List.ofFn x.2)
  let base := fun x:X=>s x.1
  let archive := fun x:X=>(⟨s x.1,List.ofFn x.2⟩:Batch)
  let limit := fun x:X=>(tape x).length
  have first : WorkTape.Priced limit tape base := WorkTape.accounted (Batch.parsed.1.reindex archive) (fun _=>le_rfl)
  have bound (x:X) : bill s k x.1 ≤2*(limit x+1) := by
    have kfit := Nat.pow_le_pow_right Nat.zero_lt_two (room x.1)
    change (s x.1).length+2^k x.1≤2*((List.ofFn x.2++false::(Files.pair (s x.1) []).reverse).length+1)
    simp only [List.length_append,List.length_cons,List.length_reverse,NativeDfsLeaf.Product.pair_size,List.length_ofFn,
      List.length_nil,Nat.add_zero]; omega
  obtain ⟨D,o,A,e,run_⟩:=paid
  have next : WorkTape.Priced limit base (fun x:X=>[truth (P x.1)]) := by
    refine ⟨D,o,A*3^e,e,?_⟩; intro x
    obtain ⟨t,ht,ok⟩:=run_ x.1
    have le := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (show bill s k x.1+1≤3*(limit x+1) by have:=bound x;omega) e)
    rw [mul_pow,←Nat.mul_assoc] at le
    exact ⟨t,ht.trans le,space_mono ok le⟩
  have computes : Computes tape (fun x:X=>[truth (P x.1)]) := WorkTape.after first next
  obtain ⟨V, law⟩:=WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize computes)
  refine ⟨Universal.U V,Universal.universal_ne V,?_⟩;intro a
  change (∃g:Fin (2^((s a).length+1))→Bool,Accepts V.decider
    (Fields.word (disk (Fields.bits (Fields.word (s a))) (List.ofFn g)))) ↔ P a
  rw [Fields.bits_word]
  exact ⟨fun ⟨g,ok⟩=>yes.mp ((law ⟨a,g⟩).mp ok),fun h=>⟨fun _=>false,(law ⟨a,fun _=>false⟩).mpr (yes.mpr h)⟩⟩

theorem by_table (width : N s k) (room : ∀a,k a≤(s a).length+1)
    (test : Test (padded s k) P) : ∃L : Language, NE L ∧ ∀a,L (Fields.word (s a)) ↔ P a := by
  have expand : WorkTape.Priced (bill s k) s (padded s k) :=
    WorkTape.preserve (WorkTape.exponential s k width) (fun _=>Nat.le_add_right ..)
  exact language room (WorkTape.read_after expand (fun _=>Nat.le_add_right ..) test)
end Paper7.WilliamsIKW.Exponential
#print axioms Paper7.WilliamsIKW.Exponential.by_table
