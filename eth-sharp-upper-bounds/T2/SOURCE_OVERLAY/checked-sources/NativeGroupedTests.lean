import NativeTestBook
import NativeBlockGroupWidth

/-! The whole left local computation with a supplied static test
description, but no selected-mask table or tracked bank. The same
ordinary run decodes the actual compact port word, prepares its
test archive, generates tracked coefficients, and evaluates the
signed finite-difference product. -/
noncomputable section
namespace SharpETH.Compact.NativeGroupedTests
open Paper7 NativeDfsControl NativeDfsControl.Files NativeDfsControl.Archive
open NativeDfsNetwork.Directory.Creation.Assemble
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open NativeBlockGroup SharpETH.Compact.ActualTrack

structure Job where
  g : Group false
  more : Nat
  p : Nat
  d : Nat
  Y : Nat
  item : Fin (more+1)→NativeTestProjection.Item g.totalWidth
  fits : ∀i,(item i).terms.length≤Y

def Job.valid (a : Job) := a.g.result.headD false
def Job.mask (a : Job) := if a.valid then a.g.result.tail else List.replicate a.g.totalWidth false

theorem mask_width (a : Job) : a.mask.length=a.g.totalWidth := by
  unfold Job.mask
  split
  · exact accepted a.g ‹a.valid=true›
  · simp

def Job.word (a : Job) : Fin a.g.totalWidth→Bool :=
  fun i=>a.mask.get (Fin.cast (mask_width a).symm i)

theorem literal_mask (a : Job) : List.ofFn a.word=a.mask := by
  apply List.ext_getElem
  · rw [List.length_ofFn,mask_width]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

def Job.script (a : Job) : NativeTestBook.Job :=
  ⟨a.more,a.g.totalWidth,a.p,a.d,a.Y,a.word,a.item,a.fits⟩

def Job.config (a : Job) :=
  pair (tally a.g.totalWidth) (pair (tally a.more) (pair (book a.script.frames)
    (pair (tally a.p) (pair (tally a.d) (tally a.Y)))))
def Job.source (a : Job) := pair a.g.source a.config
def Job.retained (a : Job) := pair a.g.result a.source
def Job.ready (a : Job) := pair [a.valid]
  (pair (tally a.p) (pair (tally (a.d+1)) a.script.exactJob.raw))

def Job.zero (a : Job) := List.replicate (a.p*(a.d+1)) false
def Job.out (a : Job) := if a.valid then a.script.exactJob.out else a.zero

theorem tag_split (a : Job) : a.g.result=a.valid::a.g.result.tail := by
  change a.g.result=(a.g.result.headD false)::a.g.result.tail
  unfold Group.result
  split <;> rfl

theorem framed : Computes Job.source Job.retained := by
  have decode : Computes Job.source (fun a=>a.g.result) :=
    (copy Job.source).first.computes.then_ ((decoded false).reindex Job.g)
  exact decode.concurrent

theorem prepare : Computes Job.retained Job.ready := by
  let src := copy Job.retained
  let cfg := src.second.second
  have pre : Prints Job.retained (fun a=>a.valid::a.g.result.tail) := src.first.congr tag_split
  have flag : Prints Job.retained (fun a=>[a.valid]) := pre.then_
    (NativeDfsLeaf.MaskFile.takeBit Job.valid (fun a=>a.g.result.tail))
  have payload := pre.then_ (dropOne Job.valid (fun a=>a.g.result.tail))
  have w : Prints Job.retained (fun a=>tally a.g.totalWidth) := cfg.first
  have padWidth := w.then_ (substitute (fun a : Job=>tally a.g.totalWidth) (fun _=>[false]))
  have zeroMask : Prints Job.retained (fun a=>List.replicate a.g.totalWidth false) := by
    apply padWidth.congr
    intro a
    rw [←List.map_eq_flatMap,List.map_const']
    simp only [tally,List.length_replicate]
  have mask : Prints Job.retained (fun a=>List.ofFn a.word) :=
    (NativeDfsLeaf.MaskFile.choose flag payload zeroMask).congr (fun a=>(literal_mask a).symm)
  let n := cfg.second.first
  let rows := cfg.second.second.first
  let p := cfg.second.second.second.first
  let d := cfg.second.second.second.second.first
  let Y := cfg.second.second.second.second.second
  have args : Prints Job.retained (fun a=>limitInput a.more a.script.input) :=
    n.both (n.both (rows.both mask))
  have book_ := args.computes.then_ (NativeTestBook.from_bits.reindex Job.script)
  have left : Computes Job.retained (fun a=>a.script.exactJob.raw) :=
    n.successor.computes.both (p.computes.both (d.computes.both (Y.computes.both book_)))
  exact flag.computes.both (p.computes.both (d.successor.computes.both left))

theorem select_out : Prints (fun a : Job=>pair a.script.exactJob.out a.ready) Job.out := by
  let src := fun a : Job=>pair a.script.exactJob.out a.ready
  let raw := copy src
  let flag := raw.second.first
  let pars := raw.second.second
  let dims : Job→Fin 2→Nat := fun a=>![a.p,a.d+1]
  have dim (i : Fin 2) : Prints src (fun a=>tally (dims a i)) := by
    fin_cases i
    · exact pars.first
    · exact pars.second.first
  have size : Prints src (fun a=>tally (a.p*(a.d+1))) := by
    apply (term src (by decide:2≤252) dims dim ((Term.var 0).times (.var 1))).congr
    intro a
    rw [Term.times_value]
    rfl
  have zero : Prints src Job.zero := by
    apply (size.then_ (substitute (fun a : Job=>tally (a.p*(a.d+1))) (fun _=>[false]))).congr
    intro a
    rw [←List.map_eq_flatMap,List.map_const']
    simp only [tally,List.length_replicate,Job.zero]
  exact NativeDfsLeaf.MaskFile.choose flag raw.first zero

theorem widths (a : Job) :
    a.script.exactJob.raw.length≤a.ready.length ∧ a.p≤a.ready.length ∧ a.d+1≤a.ready.length := by
  simp only [Job.ready,NativeDfsLeaf.Product.pair_size,List.length_singleton,tally,List.length_replicate]
  omega

theorem job_output_extent (a : Job) :
    a.script.exactJob.out.length = a.p*(a.d+1) := by
  rw [IsolatedProduct.Job.out,PermissionCoordinateInput.bytes,Nat.mul_comm]
  rfl

theorem executed :
    ∃Z : Decider,∃o : Fin Z.k,∃K k : Nat,∀ a : Job,
      let P := K*(a.source.length+1)^k
      ∃ t≤(2^IsolatedProduct.qmax a.script.exactJob+1)*P, FileCall.Returns Z o
        (Fields.word a.source) (Fields.word a.out) t P := by
  obtain ⟨D,o,A,a_,one⟩ := framed.then_ prepare
  obtain ⟨M,m,B,b,work⟩ := IsolatedProduct.executed_generated
  have printInput : Prints Job.ready (fun a=>a.script.exactJob.raw) :=
    (copy Job.ready).second.second.second
  obtain ⟨R,r,C,c,wrapped⟩ := callback printInput select_out M m
  let H := fun n : Nat => A*(n+1)^a_
  let L := fun n => n+H n
  let S := fun n => C*(L n+(L n+1)^2+1)^c
  let Q := fun n => B*(L n+1)^b
  have fee : PolyBound (fun n=>H n+1+S n+Q n) := by
    dsimp [H,L,S,Q]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,k,pay⟩ := fee
  refine ⟨call D o R,Preparation.slot o r,K,k,?_⟩
  intro a
  let n := a.source.length
  let U := K*(n+1)^k
  let q : Nat := 2^IsolatedProduct.qmax a.script.exactJob+1
  let P := B*(a.script.exactJob.raw.length+1)^b
  let B_ := C*(a.ready.length+a.script.exactJob.out.length+1)^c
  obtain ⟨t,ht,pre⟩ := one a
  obtain ⟨u,hu,step⟩ := work a.script.exactJob
  obtain ⟨v,hv,post⟩ := wrapped a u P step
  have s : a.ready.length≤L n :=
    (returned_length pre).trans (Nat.add_le_add_left ht n)
  have Rsz := widths a
  have pc : P≤Q n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Rsz.1.trans s) 1) _)
  have length_ : a.script.exactJob.out.length≤(L n+1)^2 := by
    rw [job_output_extent,pow_two]
    exact Nat.mul_le_mul ((Rsz.2.1.trans s).trans (Nat.le_succ _))
      ((Rsz.2.2.trans s).trans (Nat.le_succ _))
  have pw : B_≤S n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.add_le_add s length_) 1) _)
  obtain ⟨z,hz,native⟩ := FileCall.executed D o R r _ _ _ t v (H n) (B_+P) pre post
  have fees : H n+1+B_+P≤U := by
    have cap := pay n
    change H n+1+S n+Q n≤U at cap
    omega
  have high : H n+1+B_≤q*(H n+1+B_) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hv' : v≤B_+u := hv
  have hu' : u≤q*P := hu
  have ht' : t≤H n := ht
  have once : z≤q*U := by
    have z' : z≤(H n+1+B_)+u := by omega
    have a' : z≤q*(H n+1+B_)+q*P := z'.trans (Nat.add_le_add high hu')
    rw [←Nat.mul_add] at a'
    exact a'.trans (Nat.mul_le_mul_left q fees)
  have room : max (H n) (B_+P)≤U := max_le (by omega) (by omega)
  exact ⟨z,once,space_mono native room⟩

#print axioms executed
#print axioms framed
#print axioms prepare
#print axioms select_out
end SharpETH.Compact.NativeGroupedTests
