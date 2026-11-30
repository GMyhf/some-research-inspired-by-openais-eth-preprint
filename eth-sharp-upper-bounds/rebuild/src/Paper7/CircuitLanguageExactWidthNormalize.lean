import Paper7.CircuitLanguageExactWidthRawCompact
import Paper7.CircuitLanguageExactWidthListings

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
open ReductionLanguages WordSimulation.MultiTape

def normalize:=call compress out Listings.machine
def result:Fin normalize.k:=Preparation.slot out Listings.out
def listed (c : CircuitEncoding.Circuit (Fin w)):=Fields.word (ExplicitFile.word (compressed c))

theorem inputs_paid (c : CircuitEncoding.Circuit (Fin w)):(named c).length≤2*(CircuitEncoding.Code.write c).length+1:=by
  have pos:0<CircuitEncoding.Code.scale c.gates:=Nat.succ_pos _
  have fee:=CircuitEncoding.Code.paid c
  have le:c.gates≤c.gates*CircuitEncoding.Code.scale c.gates:=Nat.le_mul_of_pos_right _ pos
  exact (width c).trans (by omega)

theorem normalized:∃K d : ℕ,∀{w : ℕ} (c : CircuitEncoding.Circuit (Fin w)),
    let x:=Fields.word (CircuitEncoding.Code.write c)
    Decoder.At normalize result x (listed c) (K*(x.1+1)^d) ∧ (listed c).1≤K*(x.1+1)^d:=by
  obtain ⟨a,b,data⟩:=compact_file
  let fuel:=fun n : ℕ=>a*(n+1)^b
  let post:=fun n : ℕ=>100*(fuel n+(2*n+1)+2)^2
  let tariff:=fun n : ℕ=>n+(fuel n+1+post n)
  have poly:PolyBound tariff:=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    let t:=(PolyBound.constant a).mul ((I.add one).pow b)
    let u:=((PolyBound.constant 2).mul I).add one
    exact I.add ((t.add one).add ((PolyBound.constant 100).mul (((t.add u).add (PolyBound.constant 2)).pow 2)))
  obtain ⟨K,d,budget⟩:=poly
  refine ⟨K,d,?_⟩;intro w c
  let x:=Fields.word (CircuitEncoding.Code.write c)
  let z:=Fields.word (CircuitEncoding.Code.write (compressed c))
  obtain ⟨first,length_⟩:=data c
  have small:(named c).length≤2*x.1+1:=inputs_paid c
  have price:100*(z.1+(named c).length+2)^2≤post x.1:=by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change z.1+(named c).length+2≤fuel x.1+(2*x.1+1)+2
    change z.1≤fuel x.1 at length_;omega
  have next:Decoder.At Listings.machine Listings.out z (listed c) (post x.1):=by
    obtain ⟨t,ht,ok⟩:=Listings.listed (compressed c)
    exact ⟨t,ht.trans price,ok⟩
  have both:=Decoder.thenAt first next
  have fee:fuel x.1+1+post x.1≤tariff x.1:=Nat.le_add_left _ _
  have written:=Decoder.size both
  obtain ⟨t,ht,ok⟩:=both
  exact ⟨⟨t,(ht.trans fee).trans (budget x.1),ok⟩,written.trans (budget x.1)⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.normalized

