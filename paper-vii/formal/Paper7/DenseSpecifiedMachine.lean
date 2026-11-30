import Paper7.DenseSpecifiedCallback
import Paper7.DensePacketFamilyMachine

/-! Streaming every packet-local sum at one actual issued address and
multiplying its returned words costs the product of the compact-mask
budget and the printed coefficient budget, with polynomial work space. -/
noncomputable section
namespace Paper7.DenseChild.Address
open DenseCreation NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsActive NativeDfsNetwork NativePhysicalSlots.Packing MainUniform MainUniform.Numbers MainUniform.SumDispatch
open DensePacketRing NativeValueOracle
open scoped BigOperators
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 650000

def count (z:Address):=z.ticket.names
def Lsize (z:Address):=2^z.g.s.a
def coefficientGas (z:Address):=2^(z.Lsize*PacketCount.bits z.g.d.val (z.w-1))+1
def gas (z:Address):=(2^(2*z.Lsize)+1)*z.coefficientGas
def values (z:Address) (j:Fin z.count):=(Packet.calculation ⟨z,j⟩).all_
def bank (z:Address):Factors.Bank:=⟨z.S,z.w,1,z.count,z.values⟩
def bytes_ (z:Address) (j:Fin z.count):=block z.S z.w 1 (z.values j)
def output (z:Address):=block z.S z.w 1 (∏j,z.values j)
theorem size_pos (z:Address):0<z.count:=(Nat.zero_le _).trans_lt (placement z.g.s.tag ⟨0,(Nat.zero_le _).trans_lt z.g.s.active⟩).1.isLt
theorem gas_pos (z:Address):0<z.gas:=Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
theorem packet_count : N known count:=
  (copy known).computes.first.first.first.first.then_ (Physical.Source.packets_file.computes.reindex (fun z:Address=>z.g.at_))

theorem packet : Timed (key known (n:=count)) (fun j:Packet=>bytes_ j.1 j.2) (gas ∘ Sigma.fst):=by
  let key_:=key known (n:=count)
  have orig:Computes key_ (known ∘ Sigma.fst):=(copy key_).computes.first
  have here:Computes key_ Packet.raw:=(orig.first.both (copy key_).computes.second).both orig.second
  have prepare:=here.then_ Packet.source_file
  have packet_:=LocalSum.timed Packet.calculation Packet.callback
  have small:=Timed.pre (Capped.totalize prepare) packet_ (fun j=>Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
  obtain ⟨M,o,C,d,go⟩:=small
  refine ⟨M,o,C,d,?_⟩;intro j
  obtain ⟨t,ht,ok⟩:=go j
  have cap:=Nat.add_le_add_right (Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (Sample.compact (Packet.birth j))) 1
  have result:=Nat.mul_le_mul_right j.1.coefficientGas cap
  exact ⟨t,ht.trans (Nat.mul_le_mul_right _ result),ok⟩

theorem machine : Timed source output gas:=by
  have rows_:=Timed.many count bytes_ packet_count size_pos gas_pos packet
  let src:=fun z:Address=>pair ((List.ofFn z.bytes_).flatten) z.known
  have data_:Computes src (Factors.Bank.data ∘ bank):=by
    apply (copy src).computes.first.congr;intro z
    simp only [Function.comp_apply,Factors.Bank.data,List.ofFn_eq_map,←List.flatMap_def,bank]
    rfl
  have old:Computes src known:=(copy src).computes.second
  have tkt:=old.first
  have s := tkt.then_ ((Ticket.parentField 3).computes.reindex ticket)
  have w := tkt.then_ ((Ticket.pointField 7).computes.reindex ticket)
  have n := old.then_ packet_count
  have shape:Computes src (fun z=>z.bank.shape.source):=
    (constant src []).computes.both (s.both (w.both ((const src 1).both (n.both (const src 0)))))
  have post_:Computes src output:=(shape.both data_).then_ (Factors.product_file.reindex bank)
  exact Timed.pre (Capped.totalize acquire) (rows_.after post_ gas_pos) gas_pos

end Paper7.DenseChild.Address
#print axioms Paper7.DenseChild.Address.machine
