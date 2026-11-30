import Paper7.MainUniformIncidenceValue

/-! A single actual transducer for the complete signed bounded-incidence
file. Wire indices, simultaneous coefficient expansions, every correction
and the selected final output belong to the parsed arithmetic program. -/
noncomputable section
namespace Paper7.MainUniform.MarkedIncidence.Source
open Postfix JetCompilation Dag NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators

def body (p:Source):Word:=p.program.flatMap (Row.bytes p.B)
theorem rows_fit (p:Source):Checked p.B p.W p.m 0 p.program:=by
  simpa only [base,Nat.zero_mul] using topology p.B p.W p.m 0 p.term_ p.valid_ p.wide p.full
theorem printed (p:Source):readRows p.B p.W p.program.length p.body=some (p.program,[]):=by
  simpa only [body,List.append_nil] using parsed p.program p.B p.W [] p.rows_fit.fits
theorem result {S:Type} [CommRing S] [Algebra ℚ S] (p:Source) (x bank:ℕ→S) (capacity:p.c.I*p.k<p.c.Q*p.J):
    run p.W x 0 p.program bank (p.program.length-1)=p.count x:=by
  let j:Fin p.J:=⟨p.q,Nat.lt_succ_self _⟩
  have ptr:p.program.length-1=reg p.J (0+p.term_.count-1) j.val:=by have h:=p.last;change _=reg _ _ p.q;omega
  rw [ptr,←p.coefficient x capacity]
  simpa only [base,Nat.zero_mul] using execute p.W x bank 0 p.term_ j

theorem gate_bytes (B:ℕ) (rs:List Row):rs.length≤(rs.flatMap (Row.bytes B)).length:=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>simp only [List.length_cons,List.flatMap_cons,List.length_append,Row.bytes] at *;omega
theorem gate_bound (p:Source):p.program.length≤p.output.length:=by
  change _≤(pair _ p.body).length
  rw [NativeDfsLeaf.Product.pair_size];have h:=gate_bytes p.B p.program;change p.program.length≤p.body.length at h;omega
def Sound (p:Source):Prop:=readRows p.B p.W p.program.length p.body=some (p.program,[]) ∧ Checked p.B p.W p.m 0 p.program ∧
    ∀(S:Type) [CommRing S] [Algebra ℚ S] (x bank:ℕ→S),run p.W x 0 p.program bank (p.program.length-1)=p.count x
theorem sound_ (p:Source) (h:p.c.I*p.k<p.c.Q*p.J):p.Sound:=⟨p.printed,p.rows_fit,fun _ _ _ x bank=>p.result x bank h⟩

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:Source,p.c.I*p.k<p.c.Q*p.J→
    let P:=A*(p.bill+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word p.input) (Fields.word p.output) t P ∧ p.program.length≤P ∧ p.Sound:=by
  obtain ⟨D,o,A,e,go⟩:=compiled
  obtain ⟨K,d,bytes⟩:=WorkTape.size compiled pay
  have poly:PolyBound (fun n=>A*(n+1)^e+K*(n+1)^d):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,f,cost⟩:=poly
  refine ⟨D,o,C,f,?_⟩;intro p h
  obtain ⟨t,ht,ok⟩:=go p
  have full_:=cost p.bill
  have bill_:A*(p.bill+1)^e≤C*(p.bill+1)^f:=(Nat.le_add_right ..).trans full_
  exact ⟨t,ht.trans bill_,space_mono ok bill_,p.gate_bound.trans ((bytes p).trans ((Nat.le_add_left ..).trans full_)),p.sound_ h⟩
end Paper7.MainUniform.MarkedIncidence.Source
#print axioms Paper7.MainUniform.MarkedIncidence.Source.original
