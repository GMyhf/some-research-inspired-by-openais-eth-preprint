import Paper7.NormalBarrierQuotientArchiveComposition

/-! The bare circuit and its positive rank cap suffice to choose the full
slice and return the internally constructed field, winning index and score.
The whole ordinary execution obeys the 4^r time and 2^r workspace budgets. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.FromRank
open BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files CircuitEncoding CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier TraceSlices SliceScore

def bare (x : Hidden.Job) := Files.pair (Code.write x.C) (tally x.r)
def result_ (x : Hidden.Job) := ChooseSlice.result_ (ar x)

theorem naked {out : Hidden.Job → Word}
    (named : ScaledRounds.Runs source_ out (fun x=>(2^Hidden.K x)^2) (fun x=>2^Hidden.K x)) :
    ∃M : Decider, ∃o : Fin M.k, ∃A e : ℕ, ∀x : Hidden.Job,
      let P := A*(x.w+(Code.write x.C).length+1)^e
      ∃t≤4^x.r*P, FileCall.Returns M o (Fields.word (bare x)) (Fields.word (out x)) t (2^x.r*P) := by
  obtain ⟨U,u,B,b,prepare⟩ := Bare.prepare Hidden.Job.w Hidden.Job.C (fun x=>tally x.r)
  obtain ⟨D,o,A,a,run_⟩ := named
  let stage := fun n=>B*(2*(n+1))^b+1+A*(4*(n+1)+1)^a
  have poly : PolyBound (fun n=>16*(n+1)^2*stage n) := by
    dsimp only [stage];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,bill⟩ := poly
  refine ⟨call U u D,Preparation.slot u o,C,c,?_⟩;intro x
  let n := x.w+(Code.write x.C).length
  let m := n+(tally x.r).length
  let S := A*((source_ x).length+1)^a
  let I := B*(m+1)^b
  let P := C*(n+1)^c
  let q := 2^Hidden.K x
  let E := 2^x.r
  have pos : 0<q := Nat.two_pow_pos _
  have pay : 16*(n+1)^2*stage n≤P := bill n
  have small : I+1+S≤stage n := by
    have rankBound : x.r≤n := x.bound.trans (Nat.le_add_right ..)
    have len : m+1≤2*(n+1) := by dsimp only [m,tally];rw [List.length_replicate];omega
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Hidden.source_size x)) _))
  have fieldSize : q≤4*(n+1)*E := (FieldSize.field_bound ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_add_right ..))))
  have identity : E^2=4^x.r := by dsimp only [E];rw [←pow_mul,mul_comm,pow_mul];rfl
  obtain ⟨t,ct,p⟩ := prepare x
  obtain ⟨j,cj,s⟩ := run_ x
  obtain ⟨z,cz,ok⟩ := FileCall.executed U u D o _ _ _ t j I (q*S) p s
  change t≤I at ct
  change j≤q^2*S at cj
  have time_ : z≤4^x.r*P := calc
    z≤t+1+j := cz
    _≤q^2*(I+1)+q^2*S := Nat.add_le_add ((Nat.succ_le_succ ct).trans (Nat.le_mul_of_pos_left _ (by positivity))) cj
    _≤q^2*stage n := by rw [←Nat.mul_add];exact Nat.mul_le_mul_left _ small
    _≤(4*(n+1)*E)^2*stage n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left fieldSize 2)
    _=4^x.r*(16*(n+1)^2*stage n) := by rw [Nat.mul_pow,identity];ring
    _≤4^x.r*P := Nat.mul_le_mul_left _ pay
  have loose : 4*(n+1)≤16*(n+1)^2 := by nlinarith only [Nat.zero_le (n*n),Nat.zero_le n]
  have space : max I (q*S)≤E*P := calc
    max I (q*S) ≤ q*stage n := max_le ((show I≤stage n by omega).trans (Nat.le_mul_of_pos_left _ pos)) (Nat.mul_le_mul_left _ (by omega))
    _≤(4*(n+1)*E)*stage n := Nat.mul_le_mul_right _ fieldSize
    _=E*(4*(n+1)*stage n) := by ring
    _≤E*P := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ loose).trans pay)
  exact ⟨z,time_,Files.space_mono ok space⟩

theorem original : ∃M : Decider, ∃o : Fin M.k, ∃A e : ℕ, ∀x : Hidden.Job,
    let P := A*(x.w+(Code.write x.C).length+1)^e
    ∃t≤4^x.r*P, FileCall.Returns M o (Fields.word (bare x)) (Fields.word (result_ x)) t (2^x.r*P) := by
  apply naked (with_archive _)
  obtain ⟨D,o,B,b,select⟩ := ChooseSlice.work
  refine ⟨D,o,B,b,?_⟩;intro x
  have h := select (ar x)
  simpa only [ChooseSlice.Q_,degree_eq,sq] using h

theorem full (x : Hidden.Job) (cap : dimension (Hidden.predicate x)≤x.r) :
    Function.Surjective (signature (Hidden.predicate x) (ChooseSlice.linear (ar x) (ChooseSlice.winner (ar x)))) := by
  apply ChooseSlice.onto (ar x) (x.positive.trans_le x.bound)
  have field := (Hidden.chosen x).2
  have m := Nat.mul_le_mul_right (x.w-1) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) cap) 1)
  change (2^dimension (Hidden.predicate x)-1)*(x.w-1)<2^degree (ar x)
  rw [degree_eq];omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.FromRank

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.FromRank.original
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.FromRank.full
