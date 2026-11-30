import Paper7.NativeValueGatedWitness

/-! A supplied polynomial membership predicate on the original leaf
edge assignments is checked on the actual public file. An O2 query
returns the genuine partial sum, with its original multiplicities. -/
noncomputable section
namespace Paper7.NativeValueOracle.LeafSubset
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
set_option maxHeartbeats 1800000
attribute [local irreducible] OneRound Computes Prints

variable {α:Type} (node:α→Leaf) (context_:α→Files.Word) (keep:(a:α)→(node a).assignment→Bool)
abbrev Q:=Contraction.Address node
abbrev W:=Contraction.Witness node
def file (q:Q node):Files.Word:=pair (context_ q.index_) q.file
def raw (p:W node):Files.Word:=pair (file node context_ p.1) (List.ofFn p.2)
def tag (p:W node):Bool:=keep p.1.index_ (Contraction.mask_ node p).2
def membership (p:W node):Files.Word:=pair (context_ p.1.index_) (List.ofFn (Contraction.mask_ node p).2)

theorem membership_file:Prints (raw node context_) (membership node context_):=by
  let ps:=copy (raw node context_)
  let pre:=fun p:W node=>List.ofFn (Contraction.mask_ node p).2
  let suf:=fun p:W node=>List.ofFn (GlobalParityModulusCoins.cut p.1.E p.1.w p.2).2
  have layout:=ps.first.second.then_ ((Contraction.layout node).reindex (fun p:W node=>p.1))
  have words:Prints (raw node context_) (fun p=>pre p++suf p):=ps.second.congr (fun p=>List.ofFn_add)
  have parts:Prints (raw node context_) (fun p=>pair (pre p) (suf p)):=
    (layout.second.second.second.second.second.both words).then_ (splitAt_ pre suf (fun p=>tally p.1.E)
      (fun _=>by simp only [pre,tally,List.length_replicate,List.length_ofFn];rfl))
  exact ps.first.first.both parts.first

abbrev Allowed (a:α):={x:(node a).assignment//keep a x=true}
def sum_ (a:α):Integral (node a).n.scale (node a).n.ell:=
  ∑σ:Allowed node keep a,NativeCount.assignmentWeight (node a).network σ.val

theorem answer (q:Q node):
    Contraction.Address.coordinate node q (q.leaf.φ (sum_ node keep q.index_))=
      (Nat.card {y:Fin q.N→Bool//(tag node keep ⟨q,y⟩ && (Contraction.test node ⟨q,y⟩).array.verdict)=true}:FinitePrecision.Word q.w):=by
  let a:=q.index_;let E:=Contraction.Address.fields node q
  let allowed:=Allowed node keep a
  let scale:=q.leaf.n.scale;let ell:=q.leaf.n.ell
  let f:=PermissionModulusLift.lifted scale;let hm:=PermissionModulusLift.monic scale;let deg:=real_degree scale
  let b:=NativeOrder.twoBasis hm (show 0<f.natDegree by rw [deg];omega) ell
  let i':Fin (n0 scale+1):=Fin.cast (dim scale) q.i;let idx:=((finCongr deg).symm i',q.r)
  let ρ:=NativeWords.reduce (Integral scale ell) q.w
  let value:=fun σ:q.leaf.assignment=>NativeCount.assignmentWeight q.leaf.network σ
  have coord (v:Integral scale ell):Contraction.Address.coordinate node q (q.leaf.φ v)=NativeCount.coordinate b q.w idx (ρ v):=by
    change PermissionJetRingRegisters.array f hm deg (Placed.reduceAt f q.w ell v) q.r i'=_
    rw [PermissionJetRingRegisters.component];exact NativeWordJet.original_coordinate f hm deg q.w ell (ρ v) i' q.r
  let good:=fun (x:q.leaf.assignment) (y:Fin q.w→Bool)=>FiniteThreshold.number y<(NativeCount.coordinate b q.w idx (ρ (value x))).val
  have iff_ (y:Fin q.N→Bool):((tag node keep ⟨q,y⟩ && (Contraction.test node ⟨q,y⟩).array.verdict)=true) ↔
      keep a (E y).1=true ∧ good (E y).1 (E y).2:=by
    rw [Bool.and_eq_true_iff,Contraction.term,coord];rfl
  let eqv:{y:Fin q.N→Bool//(tag node keep ⟨q,y⟩ && (Contraction.test node ⟨q,y⟩).array.verdict)=true} ≃
      {w:allowed×(Fin q.w→Bool)//good w.1.val w.2}:=
    {toFun:=fun y=>⟨(⟨(E y.val).1,((iff_ _).mp y.property).1⟩,(E y.val).2),((iff_ _).mp y.property).2⟩
     invFun:=fun w=>⟨E.symm (w.val.1.val,w.val.2),(iff_ _).mpr (by rw [E.apply_symm_apply];exact ⟨w.val.1.property,w.property⟩)⟩
     left_inv:=fun y=>Subtype.ext (E.symm_apply_apply _)
     right_inv:=fun w=>by
       apply Subtype.ext;apply Prod.ext
       · apply Subtype.ext;exact congrArg Prod.fst (E.apply_symm_apply _)
       · exact congrArg (fun u:q.leaf.assignment×(Fin q.w→Bool)=>u.2) (E.apply_symm_apply (w.val.1.val,w.val.2))}
  rw [coord,Nat.card_congr eqv]
  change NativeCount.coordinate b q.w idx (ρ (∑x:allowed,value x.val))=_
  rw [map_sum];exact NativeCount.threshold_paths b q.w idx (fun x:allowed=>ρ (value x.val))

theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ node))
    (admitted:Prints (membership node context_) (fun p=>[tag node keep p])):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      ∀q:Q node,(F (Fields.word (file node context_ q)):FinitePrecision.Word q.w)=
        Contraction.Address.coordinate node q (q.leaf.φ (sum_ node keep q.index_)):=by
  let s:=file node context_;let r:=raw node context_
  have issued:Prints r (Contraction.Witness.source node):=(copy r).first.second.both (copy r).second
  have h:=OneRound.before issued.computes (Contraction.questions node O std roots)
  have length_:Prints s (fun q=>tally q.N):=(copy s).second.then_ (Contraction.witness_size node)
  obtain ⟨F,member,counts⟩:=Padding.gated O std s (Contraction.Address.N node) length_ _ _ _ h
    (Weight.after_product.reindex (Contraction.test node)) ((membership_file node context_).then_ admitted)
  exact ⟨F,member,fun q=>by rw [counts,answer node keep q]⟩

end Paper7.NativeValueOracle.LeafSubset
#print axioms Paper7.NativeValueOracle.LeafSubset.original
