import Paper7.MainUniformWorkTape
import Paper7.MainUniformCorrectionOriginal

/-! Preserve two independently generated tapes under a common, explicit
budget. Each callback is charged for the complete stored and returned words. -/
noncomputable section
namespace Paper7.MainUniform.WorkTape
open NativeDfsControl NativeDfsControl.Files Numbers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NormalBarrier.QuotientRecovery.Collection.Stream

theorem enlarge {α:Type} {old bill:α→ℕ} {s a:α→Word} (h:Priced old s a) (price:∀x,old x≤bill x):Priced bill s a:=by
  obtain ⟨D,o,A,e,go⟩:=h;refine ⟨D,o,A,e,?_⟩;intro x;obtain ⟨t,ht,ok⟩:=go x
  have fit:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (price x) 1) e)
  exact ⟨t,ht.trans fit,space_mono ok fit⟩

theorem on_ {α β:Type} {bill:α→ℕ} {s t:α→Word} (h:Priced bill s t) (f:β→α):Priced (bill∘f) (s∘f) (t∘f):=by
  obtain ⟨D,o,A,e,go⟩:=h;exact ⟨D,o,A,e,fun x=>go (f x)⟩

theorem together {α:Type} {bill:α→ℕ} {s a b:α→Word} (left:Priced bill s a) (right:Priced bill s b)
    (input:∀x,(s x).length≤bill x):Priced bill s (fun x=>pair (a x) (b x)):=by
  let temp:=fun x=>pair (a x) (s x)
  have save:Priced bill s temp:=preserve left input
  obtain ⟨K,d,len⟩:=size save input
  obtain ⟨D,o,A,e,go⟩:=right
  have req:Prints temp s:=(copy temp).second
  have out:Prints (fun x=>pair (b x) (temp x)) (fun x=>pair (a x) (b x)):=(copy _).second.first.both (copy _).first
  obtain ⟨Z,z,B,f,hw⟩:=callback req out D o
  have poly:PolyBound (fun n=>B*((K*(n+1)^d)+(n+A*(n+1)^e)+1)^f+A*(n+1)^e):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨L,h,pay⟩:=poly
  apply after save;refine ⟨Z,z,L,h,?_⟩;intro x
  obtain ⟨t,ht,ok⟩:=go x;obtain ⟨u,hu,done_⟩:=hw x t _ ok
  have output:(b x).length≤bill x+A*(bill x+1)^e:=(returned_length ok).trans (Nat.add_le_add (input x) ht)
  have bound:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (len x) output) 1) f)
  have all_:B*((temp x).length+(b x).length+1)^f+A*(bill x+1)^e≤L*(bill x+1)^h:=(Nat.add_le_add_right bound _).trans (pay _)
  exact ⟨u,hu.trans ((Nat.add_le_add_left ht _).trans all_),space_mono done_ all_⟩
end Paper7.MainUniform.WorkTape

namespace Paper7.MainUniform.Corrections.Table
open NativeDfsControl NativeDfsControl.Files NativeValueOracle.Capped WorkTape
open UniformStream UniformStream.Raster
open NormalBarrier.QuotientRecovery.Collection.Stream CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem quota:Priced (fun p=>p.source.length+p.C) source (fun p=>tally p.C):=by
  let h:=fun _:Table=>0;let bit_:=fun (_:Table) (_:ℕ)=>[true]
  obtain ⟨D,o,A,e,go⟩:=Range.generate source w h C bit_ (fun p=>total_pos _ _) (fun p=>p.capacity.le)
    (totalize width) (constant _ []) (constant _ [true]) (totalize last_) (fun _ _ _=>rfl)
  have poly:PolyBound (fun n=>n*(A*(n+1)^e)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,pay⟩:=poly;refine ⟨D,o,K,d,?_⟩;intro p
  obtain ⟨t,ht,ok⟩:=go p
  let b:=p.source.length+p.C
  have le:p.C*(A*(p.source.length+1)^e)≤K*(b+1)^d:=(Nat.mul_le_mul (Nat.le_add_left _ _)
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right _ _) 1) e))).trans (pay b)
  have tape:UniformStream.file (fun i:Table=>Range.visits i.C (h i)) (sample bit_ h) p=tally p.C:=by
    simp [UniformStream.file,Range.visits,bytes,previous,sample,col,h,bit_,Nat.mod_one,List.map_const',tally]
  rw [tape] at ok;exact ⟨t,ht.trans le,space_mono ok le⟩
end Paper7.MainUniform.Corrections.Table
#print axioms Paper7.MainUniform.WorkTape.together
#print axioms Paper7.MainUniform.Corrections.Table.quota
