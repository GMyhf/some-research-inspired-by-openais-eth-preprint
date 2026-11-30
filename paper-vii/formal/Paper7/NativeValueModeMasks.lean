import Paper7.NativeValueStageLists

/-! Each guessed group mask is read in the physical edge order of its
actual changed child. All inherited and created weights are requested
on one joint O1 layer, even though the geometry differs by group. -/
noncomputable section
namespace Paper7.NativeValueOracle.ModeMasks
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators
set_option maxHeartbeats 1800000
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes OneRound Stage

variable {α:Type} (job:α→GroupProduct.Job)
def site (p:α×Fin 64):Leaf:=((job p.1).link p.2).site
abbrev Masks (a:α):=(g:Fin 64)→(site job (a,g)).assignment
abbrev Work:=Σa,Masks job a
def words (v:Work job) (g:Fin 64):Files.Word:=List.ofFn (v.2 g)
def raw (v:Work job):Files.Word:=pair (job v.1).source (CircuitRace.words (words job v))
def childMask (v:Work job) (g:Fin 64):Mask.Item (site job):=⟨(v.1,g),v.2 g⟩

def term (v:Work job) (g:Fin 64):=(site job (v.1,g)).φ (NativeCount.assignmentWeight (site job (v.1,g)).network (v.2 g))
def select (v:Work job) (g:Fin 64):Element (job v.1).z.q.s.scale (job v.1).z.w (job v.1).z.visit.ell:=
  if g.val<(job v.1).limit.val then term job v g else 1
def bank (v:Work job):Factors.Bank:=
  let j:=job v.1
  ⟨j.z.q.s.scale,j.z.w,j.z.visit.ell,64,select job v⟩

theorem mask_source (g:Fin 64):Prints (raw job) (fun v=>Mask.source (site job) (childMask job v g)):=by
  let p:=copy (raw job)
  let z:=fun v:Work job=>(job v.1).z
  have change_:=Ticket.changed z (fun _=>g) p.first.first.second (constant (raw job) (tally g.val))
  have child:Prints (raw job) (fun v=>(site job (v.1,g)).r.source):=
    p.first.first.first.both (change_.then_ (Ticket.descend.reindex (fun v=>(z v).change g)))
  have selected:=p.second.then_ (CircuitRace.words_read (words job) g)
  exact (child.then_ (Rooted.sourceFile.reindex (fun v:Work job=>(site job (v.1,g)).r))).both selected

theorem shape:Prints (raw job) (fun v=>(bank job v).shape.source):=by
  let u:=fun v:Work job=>job v.1
  let original:=((copy (raw job)).first).then_ (GroupProduct.shape.reindex u)
  exact original.first.both (original.second.first.both (original.second.second.first.both
    (original.second.second.second.first.both ((constant (raw job) (tally 64)).both (constant (raw job) [])))))

theorem factor (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ (site job))) (g:Fin 64):
    Stage O (raw job) (fun v=>(bank job v).row g):=by
  let j:=fun v:Work job=>job v.1;let s:=raw job
  let block_:=fun (v:Work job) (a:Element (j v).z.q.s.scale (j v).z.w (j v).z.visit.ell)=>
    block (j v).z.q.s.scale (j v).z.w (j v).z.visit.ell a
  have calls:=OneRound.before (mask_source job g).computes ((Mask.staged (site job) O std roots).reindex (fun v=>childMask job v g))
  have op:Stage O s (fun v=>block_ v (term job v g)):=by
    apply (Stage.asked calls).after (Factors.product_file.reindex (fun v=>Mask.bank (site job) (childMask job v g))) |>.congr
    intro v;exact congrArg (block_ v) (Mask.total (site job) (childMask job v g))
  have one:Stage O s (fun v=>block_ v 1):=Stage.ordinary O std ((shape job).then_
    ((Bare.neutral true).reindex (fun v=>(bank job v).shape))).computes
  have flag:Prints s (fun v=>[decide (g.val<(j v).limit.val)]):=by
    apply (((constant s (tally g.val)).both (copy s).first.second).then_ (lessThan _ _)).congr
    intro v;simp only [tally,List.length_replicate];rfl
  apply (Stage.choose O std flag op one).congr;intro v
  change (if decide (g.val<(j v).limit.val) then block_ v (term job v g) else block_ v 1)=block_ v (if g.val<(j v).limit.val then term job v g else 1)
  split_ifs <;>simp_all

theorem weights (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ (site job))):
    Stage O (raw job) (fun v=>(bank job v).answer):=by
  have data:Stage O (raw job) (fun v=>(bank job v).data):=Stage.flat O std (raw job) 64
    (fun v g=>(bank job v).row g) (factor job O std roots)
  exact ((Stage.ordinary O std (shape job).computes).both O std data).after (Factors.product_file.reindex (bank job))

end Paper7.NativeValueOracle.ModeMasks
#print axioms Paper7.NativeValueOracle.ModeMasks.weights
