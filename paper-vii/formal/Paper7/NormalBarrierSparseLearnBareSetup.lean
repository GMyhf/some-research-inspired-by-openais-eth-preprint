import Paper7.NormalBarrierSparseLearnPrepared
import Paper7.NormalBarrierSparseLearnLoader
import Paper7.NormalBarrierSparseLearnUnary
import Paper7.NormalBarrierSparseLearnSize

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner.Loader
open CircuitEncoding LowWeight LowWeight.Physical NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages FiniteControl

def measure (p:Original):=p.w+(Code.write p.C).length+p.t
theorem extents (p:Original):
    (SparseBudget.source p.C p.t).length+p.w≤measure p+1 ∧
    (SparseBudget.listed p.C p.t).length≤measure p+2 ∧
    (envelope p.C p.t).length+p.t+1≤20*(measure p+2) ∧
    p.t+(SparseBudget.bits p.t).length+2≤2*(measure p+2) ∧
    lengthBase p.C p.t (SparsePhysical.radius p.w p.t)+1≤8*(measure p+2):=by
  have bound:(SparseBudget.bits p.t).length≤p.t+1:=by rw [SparseBudget.marks];exact Nat.succ_le_succ (Nat.log_le_self 2 _)
  have rad:SparsePhysical.radius p.w p.t≤p.w:=min_le_left .. 
  have pairLen (a b:List Bool):(pair a b).length=2*a.length+b.length+1:=by
    change (Fields.unary _++(_++_)).length=_
    rw [List.length_append,List.length_append,ResidueSegments.unary_length];omega
  have sizes (t:ℕ):(tally t).length=t:=List.length_replicate
  simp only [measure,SparseBudget.source,SparseBudget.listed,envelope,info,lengthBase,digits,sourceFile,
    ResidueSegments.bytes,ExplicitFile.word,pairLen,sizes,List.length_append,List.length_nil,ResidueSegments.unary_length]
  omega

theorem setup:∃M:Decider,∃o:Fin M.k,∃K e:ℕ,∀p:Original,
    Decoder.At M o (Fields.word (SparseBudget.source p.C p.t)) (Fields.word (state (start p))) (K*(measure p+1)^e):=by
  let env:=fun p:Original=>envelope p.C p.t;let numeral:=fun p:Original=>digits p.t
  have before:Prints env numeral:=(copy env).first
  have after_:Prints (fun p:Original=>pair (tally p.t) (env p)) (fun p=>state (start p)):=prepared
  obtain ⟨Q,b,B,j,join⟩:=callback before after_ unaryMachine unaryPort
  obtain ⟨P,a,f,A,i,pre,printed⟩:=parser
  let D:=call CountCompiler.Listings.machine CountCompiler.Listings.out P
  let h:=Preparation.slot CountCompiler.Listings.out a
  let cost:=fun n:ℕ=>100*(n+3)^2+1+A*(n+3)^i+1+(B*(20*(n+2))^j+100*(2*(n+2))^2)
  have poly:PolyBound cost:=by
    dsimp only [cost];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,paid⟩:=poly
  refine ⟨call D h Q,Preparation.slot h b,K,e,?_⟩;intro p
  let C:=p.C;let t:=p.t;let n:=measure p;let x:=Fields.word (SparseBudget.source C t);let y:=Fields.word (SparseBudget.listed C t)
  have size_:=extents p
  have named:=SparseBudget.name_file C (SparseBudget.bits t)
  have parsed:=pre y
  rw [printed] at parsed
  have early:=Decoder.thenAt named parsed
  change Decoder.At D h x (Fields.word (env p)) (100*(x.1+p.w+2)^2+1+A*(y.1+1)^i) at early
  have head:x.1+p.w+2≤n+3:=by change (SparseBudget.source p.C p.t).length+p.w+2≤measure p+3;omega
  have sizeY:y.1+1≤n+3:=by change (SparseBudget.listed p.C p.t).length+1≤measure p+3;omega
  obtain ⟨u,hu,halt,zero,bytes⟩:=expanded t
  have number:=FileCall.from_clock unaryMachine unaryPort _ _ u ⟨halt,zero,bytes⟩
  obtain ⟨v,hv,done_⟩:=join p u u number
  have finish:Decoder.At Q b (Fields.word (env p)) (Fields.word (state (start p))) v:=⟨v,le_rfl,done_.1,done_.2.1,done_.2.2.1⟩
  obtain ⟨r,hr,yes,home,file⟩:=Decoder.thenAt early finish
  have one:=Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left head 2)
  have two:=Nat.mul_le_mul_left A (Nat.pow_le_pow_left sizeY i)
  have three:=Nat.mul_le_mul_left B (Nat.pow_le_pow_left size_.2.2.1 j)
  have four:=Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left size_.2.2.2.1 2)
  change v≤B*((envelope p.C p.t).length+(tally p.t).length+1)^j+u at hv
  rw [show (tally p.t).length=p.t from List.length_replicate] at hv
  refine ⟨r,le_trans ?_ (paid n),yes,home,file⟩
  change r≤100*(n+3)^2+1+A*(n+3)^i+1+(B*(20*(n+2))^j+100*(2*(n+2))^2)
  dsimp only [n] at *;change u≤100*(p.t+(SparseBudget.bits p.t).length+2)^2 at hu
  omega

end Paper7.NormalBarrier.SparseLearner.Loader
#print axioms Paper7.NormalBarrier.SparseLearner.Loader.extents
#print axioms Paper7.NormalBarrier.SparseLearner.Loader.setup
