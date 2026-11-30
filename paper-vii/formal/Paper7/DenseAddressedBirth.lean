import Paper7.DenseChildFibres
import Paper7.DenseTaperedBatch
import Paper7.NativeDfsPostedCreation

/-! A compressed assignment is passed directly to the real immutable
root-creation descriptor. Its public probe parameter and the parent
group's screened address are obtained from the actual issued ticket. -/
noncomputable section
namespace Paper7.DenseChild
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeDfsNetwork
open NativeDfsNetwork.PacketPorts NativeDfsNetwork.PortWords NativePhysicalSlots.Packing
open DensePacketRing
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Sample where
  birth : Birth
  h : ℕ
abbrev Sample.bits (z : Sample) := MaskFile.mask z.birth.ports.length z.h
abbrev Sample.created (z : Sample) := z.birth.create z.bits
def Sample.source (z : Sample) := pair z.birth.ticket.file (pair (CircuitEncoding.Code.field z.birth.q.z.B z.birth.p.val) z.bits)
def Sample.job (z : Sample) := z.created.req.source
def Sample.gas (z : Sample) := 2^((2^z.birth.q.s.a)*PacketCount.bits z.birth.q.d.val (z.birth.z.w-1))+1

theorem Sample.prepared : Prints Sample.source Sample.job := by
  have old:=copy Sample.source
  have hdr:=old.first.then_ (Ticket.printed.reindex (fun z : Sample=>z.birth.ticket))
  apply (hdr.both old.second).congr
  intro z
  let b:=z.birth
  have same:=b.request z.bits b.z.w le_rfl (MaskFile.size _ _)
  exact same

theorem Sample.entry : Timed Sample.source (fun z=>z.created.result) Sample.gas := by
  obtain ⟨D,k,C,c,go⟩:=created_file
  have callback : Timed Sample.job (fun z=>z.created.result) Sample.gas := by
    refine ⟨D,k,C,c,?_⟩;intro z
    obtain ⟨t,ht,ok⟩:=go z.created
    let r:=z.created.req
    let P:=z.birth.p
    let g:=z.birth.q.g
    have bound : r.tile.rows P g≤2^z.birth.q.s.a := by
      let k:=P
      let G:=(NativePhysicalSlots.fromEdges r.loc).layout
      let f:=fun i : Fin (r.tile.rows k g)=>G.rowSlot k (r.tile.rowAt k ⟨g,i⟩)
      have inj : Function.Injective f := by
        intro i j eq_
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((r.tile.rowAt k).injective (G.row_inj k eq_))).2
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj
    have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.mul_le_mul_right (PacketCount.bits z.birth.q.d.val (z.birth.z.w-1)) bound)
    exact ⟨t,ht.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 1)),ok⟩
  exact Timed.pre Sample.prepared callback (fun _=>Nat.zero_lt_succ _)

theorem Sample.compact (b : Birth) : b.ports.length≤2*2^b.q.s.a := by
  have bound:=packet_degree b.q.s.x b.q.s.y b.q.r b.q.c b.q.g (placement b.q.s.tag) (unique b.q.s.tag) b.p
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr (position b.own b.p))).le.trans bound

end Paper7.DenseChild
#print axioms Paper7.DenseChild.Sample.entry
#print axioms Paper7.DenseChild.Sample.compact
