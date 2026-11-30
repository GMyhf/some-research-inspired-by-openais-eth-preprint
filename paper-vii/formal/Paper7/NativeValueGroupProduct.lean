import Paper7.NativeValueContractionOriginal
import Paper7.NativeValuePublicReplies
import Paper7.NativeDfsHistoryOrdinate

/-! The ordinary outer machine builds each requested child from the same
stored visit and tuple. Its one oracle batch gives the complete child
words, followed by the arithmetic of the original group accumulator. -/
noncomputable section
namespace Paper7.NativeValueOracle.GroupProduct
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf NativeDfsLeaf.RingFiles
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open scoped BigOperators
set_option maxHeartbeats 1800000
attribute [local irreducible] PermissionModulusLift.lifted Prints Computes OneRound Relative

structure Job where
  base:Link
  limit:Fin 65
abbrev Job.z (j:Job):=j.base.z
def Job.source (j:Job):Files.Word:=pair (pair j.z.q.rootDims j.z.file) (tally j.limit.val)
def Job.group (j:Job) (i:Fin j.limit.val):Fin 64:=⟨i.val,by have h:=j.limit.isLt;omega⟩
def Job.link (j:Job) (g:Fin 64):Link:=⟨j.base.h,j.z.change g,j.base.hist,j.base.ok⟩
def Job.child (j:Job) (i:Fin j.limit.val):Leaf:=(j.link (j.group i)).site
def Job.values (j:Job) (g:Fin 64):Element j.z.q.s.scale j.z.w j.z.visit.ell:=(j.link g).site.result
def Job.bank (j:Job):Factors.Bank:=⟨j.z.q.s.scale,j.z.w,j.z.visit.ell,j.limit.val,fun i=>j.values (j.group i)⟩
def Job.answer (j:Job):Files.Word:=block j.z.q.s.scale j.z.w j.z.visit.ell (Control.prefixValue j.values j.limit.val)

theorem prefix_product {R:Type*} [CommMonoid R] (v:Fin 64→R) (m:ℕ) (hm:m≤64):
    Control.prefixValue v m=∏i:Fin m,v ⟨i.val,Nat.lt_of_lt_of_le i.isLt hm⟩:=by
  induction m with
  | zero=>simp [Control.prefixValue]
  | succ m ih=>
    rw [Control.prefixValue,Fin.prod_univ_castSucc,ih (Nat.le_of_succ_le hm)]
    have lt:m<64:=by omega
    simp [Nat.mod_eq_of_lt lt]
theorem Job.finished (j:Job):j.bank.answer=j.answer:=by
  apply congrArg (block j.z.q.s.scale j.z.w j.z.visit.ell)
  exact (prefix_product j.values j.limit.val (by have h:=j.limit.isLt;omega)).symm

theorem shape:Prints Job.source (fun j=>j.bank.shape.source):=by
  let src:=copy Job.source
  let ticket:Prints Job.source (fun j=>j.z.file):=src.first.second
  have scale:=ticket.then_ ((Ticket.parentField 3).reindex Job.z)
  have width_:=ticket.then_ ((Ticket.pointField 7).reindex Job.z)
  have ell:=ticket.then_ ((Ticket.parentField 7).reindex Job.z)
  exact (constant Job.source []).both (scale.both (width_.both (ell.both (src.second.both (constant Job.source [])))))

variable {α:Type} (job:α→Job)
abbrev Index:=Σa,Fin (job a).limit.val
def child (i:Index job):Leaf:=(job i.1).child i.2
def raw (a:α):Files.Word:=(job a).source
def request (i:Index job):Files.Word:=pair (raw job i.1) (tally i.2.val)
theorem child_source:Prints (request job) (fun i=>(child job i).r.source):=by
  let input:=copy (request job)
  let z:=fun i:Index job=>(job i.1).z
  let g:=fun i:Index job=>(job i.1).group i.2
  have changed:=Ticket.changed z g input.first.first.second input.second
  exact input.first.first.first.both (changed.then_ (Ticket.descend.reindex (fun i=>(z i).change (g i))))

theorem original (O:Input→ℕ) (std:CountCompiler.IsCount O) (roots:Archived.OriginalComputes (Mask.read_ (child job))):
    ∃F:Input→ℕ,Complexity.SharpP (CountBits.oracle O) F ∧
      Relative (CountBits.oracle F) (raw job) (fun a=>(job a).answer):=by
  obtain ⟨F,member,coordinate,_⟩:=Contraction.original_file (child job) O std roots
  have all_:=Contraction.complete_plan (child job) F coordinate
  have entries:=OneRound.before (child_source job).computes all_
  have count_:Prints (raw job) (fun a=>tally (job a).limit.val):=(copy (raw job)).second
  have bank:OneRound (CountBits.oracle F) (raw job) (fun a=>(job a).bank.data):=
    OneRound.many (raw job) (fun a=>(job a).limit.val) (fun a i=>(job a).bank.row i) count_ entries
  have result:=bank.public_suffix F (shape.reindex job) (Factors.product_file.reindex (fun a=>(job a).bank))
  exact ⟨F,member,result.congr (fun a=>(job a).finished)⟩

/-- A completed public mode product evaluates all 64 original child
contractions in their specified common ring, in the original label order. -/
def at_mode (b:Level) (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)) (m:Fin 65):Job:=
  ⟨b.link t j a 0,m⟩
theorem at_mode_answer (b:Level) (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)) (m:Fin 65):
    (at_mode b t j a m).answer=
      block b.s.scale (b.w t) b.z.ell (Control.prefixValue (b.values t j a) m.val):=rfl

theorem complete_mode (b:Level) (t:b.z.points) (j:Fin (b.q t).N) (a:Control.Pick ((b.q t).visit j)):
    (at_mode b t j a ⟨64,by decide⟩).answer=block b.s.scale (b.w t) b.z.ell (∏g,b.values t j a g):=by
  rw [at_mode_answer,prefix_product _ 64 le_rfl]

end Paper7.NativeValueOracle.GroupProduct
#print axioms Paper7.NativeValueOracle.GroupProduct.original
#print axioms Paper7.NativeValueOracle.GroupProduct.complete_mode
