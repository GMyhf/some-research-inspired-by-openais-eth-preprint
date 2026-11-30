import Paper7.CircuitLanguageExactWidthNamedPrinter
import Paper7.CircuitLanguageExactWidthPhysical
import Paper7.CircuitLanguageExactWidthListings

/-! The final explicit circuit has exactly the independently requested
number of free inputs. Every intermediate file is a real standard
two-track output, passed to the next fixed machine with its head at
zero. Printing and listing the fixed-width target are both charged. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open ReductionLanguages WordSimulation.MultiTape

def instance_ (V : Verifier) (x : Input) (m : ℕ):=Named.expanded (target V x m)
def namedFile (V : Verifier) (x : Input) (m : ℕ):=Fields.word (ExplicitFile.word (instance_ V x m))

theorem truth (V : Verifier) (x : Input) (m : ℕ) (y : Fin m→Bool):
    (instance_ V x m).eval y=true ↔ Accepts V.decider (pair x y):=by
  change (Named.expanded (target V x m)).eval y=true ↔ _
  rw [Named.expanded_value _ _ (target_legal V x m)]
  exact (assignments V x m).2.2.2.2 y

theorem compiled (V : Verifier):∃P : Decider,∃o : Fin P.k,∃K e : ℕ,∀x m,
    Decoder.At P o (request x m) (namedFile V x m) (K*(x.1+m+2)^e) ∧ (namedFile V x m).1≤K*(x.1+m+2)^e:=by
  obtain ⟨R,i,a,b,make⟩:=constructed V
  obtain ⟨U,j,c,d,convert⟩:=Named.translator
  let M:=fun z : ℕ=>a*(z+1)^b
  let T:=fun z : ℕ=>c*(M z+1)^d
  let F:=fun z : ℕ=>100*(M z+T z+z+2)^2
  let P:=fun z : ℕ=>3*(z+1)+(M z+1+T z+1+F z)
  have poly:PolyBound P:=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    let m:= (PolyBound.constant a).mul ((I.add one).pow b)
    let t:= (PolyBound.constant c).mul ((m.add one).pow d)
    let f:= (PolyBound.constant 100).mul ((((m.add t).add I).add (PolyBound.constant 2)).pow 2)
    exact ((PolyBound.constant 3).mul (I.add one)).add ((((m.add one).add t).add one).add f)
  obtain ⟨K,e,bound⟩:=poly
  refine ⟨call (call R i U) (slot i j) Listings.machine,slot (slot i j) Listings.out,K,e,?_⟩
  intro x m
  let z:=x.1+m+1
  let D:=target V x m
  let N:=Named.fileLength D
  let ckt:=instance_ V x m
  let middle_:=Fields.word (CircuitEncoding.Code.write ckt)
  have a1:Decoder.At R i (request x m) (circuitFile V x m) (M z):=(make x m).1
  have nbound:N≤M z:=(make x m).2
  have b1:=convert D (target_legal V x m)
  have price_:c*(N+1)^d≤T z:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right nbound 1) _)
  have b2:Decoder.At U j (circuitFile V x m) middle_ (T z):=by
    obtain ⟨u,hu,rest⟩:=b1;exact ⟨u,hu.trans price_,rest⟩
  have middleSize:middle_.1≤M z+T z:=(Decoder.size b2).trans (Nat.add_le_add_right nbound _)
  have next:=Listings.listed ckt
  have wide:m≤z:=by unfold z;omega
  have nextPrice:100*(middle_.1+m+2)^2≤F z:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have c1:Decoder.At Listings.machine Listings.out middle_ (namedFile V x m) (F z):=by
    obtain ⟨t,ht,h⟩:=next;exact ⟨t,ht.trans nextPrice,h⟩
  have all:=Decoder.thenAt (Decoder.thenAt a1 b2) c1
  have src:(request x m).1≤3*(z+1):=request_size x m
  have both:(request x m).1+(M z+1+T z+1+F z)≤P z:=Nat.add_le_add_right src _
  have cap:P z≤K*(x.1+m+2)^e:=bound z
  obtain ⟨u,hu,state⟩:=all
  exact ⟨⟨u,(hu.trans (Nat.le_add_left _ _)).trans (both.trans cap),state⟩,
    (Decoder.size (Decoder.thenAt (Decoder.thenAt a1 b2) c1)).trans (both.trans cap)⟩

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.compiled
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.truth
