import Paper7.CircuitOracleWitnessExpandedMachine
import Paper7.CircuitOracleWitnessAddressShape
import Paper7.CircuitOracleWitnessPrice

namespace Paper7.CircuitLanguages.Relativized.WitnessMachine
open WordSimulation.MultiTape Counter Probes ReductionLanguages Gates Preparation

def sourceBound (n : ℕ):=let N:=3*n+n+1;(3*N+6)*(8*N+18)
def queryBound (n : ℕ):=(sourceBound n+3)^2*n
theorem source_poly:PolyBound sourceBound:=by
  unfold sourceBound;dsimp only
  repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul
theorem query_poly:PolyBound queryBound:=((source_poly.add (PolyBound.constant 3)).pow 2).mul PolyBound.identity

def none_ (w : ℕ):Fin w→Option Bool:=fun _=>none
theorem empty (w : ℕ):(WitnessSearch.controls [] : Fin w→Option Bool)=none_ w:=by funext i;simp [WitnessSearch.controls,none_]
def unrestricted (c : Circuit w):=WitnessSearch.restricted c (none_ w)

theorem expanded_bound (a : Exponent) (c : Circuit w):
    (File.write (unrestricted c)).length≤sourceBound (WitnessPrice.scale a (File.write c).length w):=by
  let s:=(File.write c).length
  let n:=WitnessPrice.scale a s w
  obtain ⟨left,right,_⟩:=WitnessPrice.bounds a s w
  have le:3*s+w+1≤3*n+n+1:=by omega
  apply (WitnessPlan.expanded_size c).trans
  change (3*(3*s+w+1)+6)*(8*(3*s+w+1)+18)≤(3*(3*n+n+1)+6)*(8*(3*n+n+1)+18)
  gcongr

theorem address_eq (e : ℕ→ℕ) (c : Circuit w):WitnessAddressFile.address_ e (unrestricted c)=WitnessSearch.address e c []:=by
  unfold WitnessSearch.address WitnessAddressFile.address_;rw [empty];rfl

theorem address_bound (a : Exponent) (c : Circuit w):
    (WitnessSearch.address a.ticks c []).length≤queryBound (WitnessPrice.scale a (File.write c).length w):=by
  rw [←address_eq,WitnessAddressFile.number a.ticks (unrestricted c) (WitnessShape.normalized c (none_ w))]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right (expanded_bound a c) 3) 2) (WitnessPrice.bounds ..).2.2

def first (a : Exponent):=Preparation.call WitnessPlan.expanded WitnessPlan.destination (WitnessAddressFile.device a)
def addressPort (a : Exponent):Fin (first a).k:=Preparation.slot WitnessPlan.destination (WitnessAddressFile.port_ a)

set_option maxHeartbeats 4000000 in
theorem address_written (a : Exponent):∃C D : ℕ,∀{w : ℕ} (c : Circuit w),
    let x:=Fields.word (File.write c);let n:=WitnessPrice.scale a x.1 w;let q:=WitnessSearch.address a.ticks c []
    ∃t≤C*(n+1)^D,let S:=run (first a).machine ((first a).initial x) t
      (first a).stopped S ∧ S.head (addressPort a)=0 ∧ S.tape (addressPort a)=RawWriter.sourceCell (Fields.word q):=by
  obtain ⟨k,b,make⟩:=WitnessPlan.physical
  obtain ⟨p,f,tariff⟩:=CircuitPad.rate a
  let fee:=fun n=>k*(n+n+1)^b+1+(p*(sourceBound n+2)^f*n+queryBound n+4)
  have poly:PolyBound fee:=by
    let I:=PolyBound.identity
    let one:=PolyBound.constant 1
    exact ((((PolyBound.constant k).mul (((I.add I).add one).pow b)).add one).add
      (((((PolyBound.constant p).mul ((source_poly.add (PolyBound.constant 2)).pow f)).mul I).add query_poly).add (PolyBound.constant 4)))
  obtain ⟨C,D,cap⟩:=poly
  refine ⟨C,D,?_⟩;intro w c
  let x:=Fields.word (File.write c)
  let n:=WitnessPrice.scale a x.1 w
  let E:=unrestricted c
  let y:=Fields.word (File.write E)
  let q:=WitnessSearch.address a.ticks c []
  have ys:y.1≤sourceBound n:=expanded_bound a c
  have norm:w≤y.1:=WitnessShape.normalized c _
  have bw:=CircuitPad.header_fits E
  have bounds:=WitnessPrice.bounds a x.1 w
  have order:x.1+w+1≤n+n+1:=by omega
  obtain ⟨t,ht,stop,home,file⟩:=make c
  obtain ⟨u,hu,done,ready,bytes⟩:=WitnessAddressFile.printed a E norm
  have rate:=tariff y.1 (CircuitEncoding.Code.width w E.gates) w 1 (y.1+1) (by omega) (by change _≤(File.write E).length+1;omega) (by omega) (by omega)
  have price:CircuitScan.runtime a y.1 (CircuitEncoding.Code.width w E.gates) w 1≤p*(sourceBound n+2)^f*n:=
    rate.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) f)) bounds.2.2)
  have qsz: (WitnessAddressFile.address_ a.ticks E).length≤queryBound n:=by rw [show WitnessAddressFile.address_ a.ticks E=q from address_eq ..];exact address_bound a c
  have firstFee:t≤k*(n+n+1)^b:=ht.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_left order b))
  obtain ⟨s,hs,halt,ports,_⟩:=Preparation.postcall WitnessPlan.expanded (WitnessAddressFile.device a) WitnessPlan.destination x y t u stop home
    (fun z j=>congrFun (congrFun file z) j) done
  have budget:s≤fee n:=by
    change u≤CircuitScan.runtime a y.1 (CircuitEncoding.Code.width w E.gates) w 1+(WitnessAddressFile.address_ a.ticks E).length+4 at hu
    dsimp only [fee];omega
  refine ⟨s,budget.trans (cap n),halt,(ports _).1.trans ready,?_⟩
  exact (ports (WitnessAddressFile.port_ a)).2.trans (bytes.trans (congrArg (fun x=>RawWriter.sourceCell (Fields.word x)) (address_eq a.ticks c)))

end Paper7.CircuitLanguages.Relativized.WitnessMachine
#print axioms Paper7.CircuitLanguages.Relativized.WitnessMachine.address_written
