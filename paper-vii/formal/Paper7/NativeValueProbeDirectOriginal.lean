import Paper7.NativeValueProbeOwners
import Paper7.NativeValueProbeRowOutput
import Paper7.NativeValueWeightedReadout

/-! Full original probe by one independent X,Y witness and its final
coordinate threshold. All inherited factors use the same inner O1
round. Matrix rows are computed directly on the ordinary machine. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeDirect
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages PermissionModulusSchedule
open scoped BigOperators
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes OneRound Stage
set_option maxHeartbeats 800000
set_option Elab.async false
def bank (v:Draw):Factors.Bank:=
  let q:=v.1
  ⟨q.level.s.scale,q.level.w q.t,q.level.z.ell,edges q,fun e=>q.level.φ q.t (affine v e)⟩
theorem row_shape:Prints rawDraw (fun v=>(bank v).shape.source):=by
  let ctx:=(copy rawDraw).first;let get:=fun j=>ctx.then_ ((ProbeRaised.field_ j).reindex (fun v:Draw=>v.1))
  have width:=ctx.then_ (ProbeRaised.width.reindex (fun v:Draw=>v.1))
  exact (constant rawDraw []).both ((get 3).both (width.both ((get 7).both ((get 0).both (constant rawDraw [])))))
theorem row_data:Prints rawDraw (fun v=>(bank v).data):=
  ChoiceGrid.collect rawDraw (fun v=>edges v.1) (fun v e=>(bank v).row e)
    ((copy rawDraw).first.then_ ((ProbeRaised.field_ 0).reindex (fun v:Draw=>v.1))) ProbeRow.affine_file
theorem row_product:Prints rawDraw (fun v=>(bank v).answer):=
  (row_shape.both row_data).then_ (Capped.totalize (Factors.product_file.reindex bank))
theorem head_file:Prints rawDraw (fun v=>head (bank v).s (bank v).w (bank v).ell):=
  row_shape.then_ ((emits_header Bare.Problem.source (by decide:5≤252) (fun a=>Bare.fields a 2) (Bare.measured 2) 5 le_rfl).reindex
    (fun v:Draw=>(bank v).shape))

variable {α:Type} (asked:α→At)
def domain:WeightedPaths.Domain α where
  source:=ModeSample.file asked
  s a:=(asked a).level.s.scale
  w a:=(asked a).level.w (asked a).t
  ell a:=(asked a).level.z.ell
  bits a:=size_ (asked a)
  value a d:=weight ⟨asked a,d⟩
def draw (u:WeightedPaths.Choice (domain asked)):Draw:=⟨asked u.1,u.2⟩
abbrev Sources:=Archived.OriginalComputes (ProbeOwners.read_ (draw asked))
theorem dimensions:WeightedPaths.Dimensions (domain asked):=
  ⟨((ProbeRaised.field_ 0).tallyAdd (ProbeRaised.field_ 0)).reindex asked,ProbeRaised.width.reindex asked,
    (ProbeRaised.source.then_ (Rooted.extension.reindex (fun q=>(ProbeRaised.atPoint q).r))).reindex asked,(ProbeRaised.field_ 7).reindex asked⟩
theorem inner (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Sources asked):
    Stage O (WeightedPaths.file (domain asked)) (WeightedPaths.output (domain asked)):=by
  let v:=draw asked;let s:=WeightedPaths.file (domain asked)
  let verts:=ProbeOwners.bank v
  let file_:=fun u=>pair (head (bank (v u)).s (bank (v u)).w (bank (v u)).ell) (pair (verts u).answer (bank (v u)).answer)
  have vertex:Stage O s (fun u=>(verts u).answer):=
    (Stage.asked (ProbeOwners.factors v O std roots)).after (Factors.product_file.reindex verts)
  have pair_:Stage O s file_:=(Stage.ordinary O std ((head_file.reindex v).computes)).both O std
    (vertex.both O std (Stage.ordinary O std ((row_product.reindex v).computes)))
  let T:=fun u=>Element (bank (v u)).s (bank (v u)).w (bank (v u)).ell
  let l:(u:WeightedPaths.Choice (domain asked))→T u:=fun u=>∏i,(verts u).factor i
  let r:(u:WeightedPaths.Choice (domain asked))→T u:=fun u=>∏i,(bank (v u)).factor i
  let op:=computed true (fun u=>(bank (v u)).s) (fun u=>(bank (v u)).w) (fun u=>(bank (v u)).ell) l r
    (a:=file_) (copy file_).first (copy file_).second.first (copy file_).second.second
  apply (pair_.after op.computes).congr;intro u
  let q:=(v u).1;let π:=q.level.φ q.t
  apply congrArg (block _ _ _)
  change l u*r u=π (vertices (v u)*∏e,affine (v u) e)
  rw [map_mul,map_prod];exact congrArg (·*r u) (ProbeOwners.actual v u)

theorem result (a:α):WeightedPaths.answer (domain asked) a=((asked a).level.q (asked a).t).sample
    ((asked a).level.values (asked a).t) (asked a).j.val:=actual (asked a)
theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Sources asked):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧ OneRound (CountBits.oracle F) (ModeSample.file asked) (ModeSample.value asked):=by
  obtain ⟨F,sharp,_,whole⟩:=WeightedPaths.original_file _ (dimensions asked) O std (inner asked O std roots)
  exact ⟨F,sharp,whole.congr (fun a=>congrArg (block _ _ _) (result asked a))⟩

theorem ordinary (hyp:CountsInFP) (roots:Sources asked):Prints (ModeSample.file asked) (ModeSample.value asked):=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  have whole:=WeightedPaths.ordinary_file _ (dimensions asked) hyp O std (hyp O sharp) (inner asked O std roots)
  exact whole.congr (fun a=>congrArg (block _ _ _) (result asked a))

end Paper7.NativeValueOracle.ProbeDirect
#print axioms Paper7.NativeValueOracle.ProbeDirect.original
#print axioms Paper7.NativeValueOracle.ProbeDirect.ordinary
