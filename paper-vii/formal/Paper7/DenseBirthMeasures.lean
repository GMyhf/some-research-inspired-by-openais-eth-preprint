import Paper7.DenseAddressedBirth
import Paper7.MainUniformLabelNumbers

/-! Counting real selected ports in the actual descriptor requires no
child entry and no precomputed occupancy table. Both the slot predicate
and its public ordered list are obtained from the physical packing. -/
noncomputable section
namespace Paper7.DenseChild
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsNetwork
open NativeDfsNetwork.PacketPorts NativeDfsNetwork.PortWords NativePhysicalSlots NativePhysicalSlots.Packing
open NativeDfsNetwork.Scan NativeGraphQuery NativeGraphTrial NativeDfsLeaf.RingFiles MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 550000

def birthFile (b : Birth) := pair b.ticket.file (tally b.p.val)
def flags (b : Birth) := masks b.x b.y b.q.d b.q.g b.p

theorem measure : Prints birthFile flags := by
  let data:=fun b:Birth=>parentDims b.q.s.E b.q.s.V b.q.s.H b.q.s.a b.q.d.val b.q.g.val b.p.val
  have fields (i:Fin 14) : Prints birthFile (fun b=>tally (data b i)) := by
    let rule (b:Birth):=mask_field b.q.s.E b.q.s.V b.q.s.H b.q.s.a b.z.w b.z.visit.ell b.z.arg.n b.q.d.val (b.z.w-1)
      b.p.val b.q.g.val b.q.at_.point.val.val i
    by_cases yes:i=9
    · exact (copy birthFile).second.congr (fun b=>congrArg tally ((rule b).trans (if_pos yes)).symm)
    · by_cases keep:keepField i=true
      · exact ((copy birthFile).first.then_ ((Ticket.headerField i).reindex Birth.ticket)).congr
          (fun b=>congrArg tally (((rule b).trans (if_neg yes)).trans (if_pos keep)).symm)
      · exact (constant birthFile (tally 0)).congr (fun b=>congrArg tally (((rule b).trans (if_neg yes)).trans (if_neg keep)).symm)
  have geometry:= (copy birthFile).first.then_ (Ticket.printed.reindex Birth.ticket) |>.second.first
  have input:=frame birthFile (by decide:14≤252) data (fun b=>b.q.z.geometry) fields geometry
  obtain ⟨D,o,F,A,e,clk,go⟩:=PacketPorts.ordinary
  exact input.raw clk (fun b=>go _ _ _ _ b.x b.y b.q.s.Y b.q.s.X b.q.d b.q.g b.p b.q.s.word_bound)

theorem ones {E : ℕ} (f : Fin E→Bool) : (List.ofFn f).flatMap Numbers.keep=tally (slots f).length := by
  change (List.ofFn f).flatMap (fun b=>if b then [true] else [])=_
  rw [List.flatMap_def,List.map_ofFn]
  change (List.ofFn (fun j=>if f j then [true] else [])).flatten=_
  rw [all_slots,List.map_const',tally]

theorem how_many : N birthFile (fun b=>b.ports.length) := by
  apply (measure.then_ (substitute flags Numbers.keep)).computes.congr
  intro b
  let x:=fun _ : Fin b.q.geometry.E => false
  have count:=congrArg List.length (section_word b.x b.y b.q.d b.q.g b.p x)
  change ((slots (incidents b.own b.p)).map x).length=_ at count
  simp only [List.length_map,List.length_append] at count
  simp only [flags,masks,List.flatMap_append,ones,tally,←List.replicate_add,←count]

theorem identifier : Computes birthFile (fun b=>CircuitEncoding.Code.field b.q.z.B b.p.val) := by
  let size:=fun b:Birth=>b.q.z.B
  let index:=fun b:Birth=>b.p.val
  let ctx:=fun b:Birth=>pair (tally (size b)) (tally (index b))
  have head_:Prints birthFile (fun b=>tally (size b)):=(copy birthFile).first.then_ ((Ticket.parentField 8).reindex Birth.ticket)
  exact (head_.both (copy birthFile).second).then_ (NativePublicNumbers.binary_from ctx size index
    (fun b=>b.bounded.trans_lt Nat.lt_two_pow_self) (copy ctx).first (copy ctx).second) |>.computes

end Paper7.DenseChild
#print axioms Paper7.DenseChild.measure
#print axioms Paper7.DenseChild.how_many
#print axioms Paper7.DenseChild.identifier
