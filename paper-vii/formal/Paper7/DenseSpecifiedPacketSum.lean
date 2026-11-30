import Paper7.DenseChildPhysicalFactors
import Paper7.DenseSpecifiedRequest

/-! The measured local work word has precisely one coefficient factor
followed by its two physical tables of retained incidences. Compacting
the product recovers the independent sum on the real child graph. -/
noncomputable section
namespace Paper7.DenseChild.Packet
open DenseCreation NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open NativeDfsActive NativeDfsNetwork NativeDfsNetwork.PacketPorts NativeDfsNetwork.PortWords NativePhysicalSlots.Packing
open CircuitBlocks.Boundary.BlockEntry MainUniform DensePacketRing
open scoped BigOperators
set_option maxHeartbeats 650000

abbrev weighL (z:Address) (i:Fin z.m) (b:Bool) : Element z.S z.w 1 := (z.L.weighed z.w i b:Element z.S z.w 1)
abbrev weighR (z:Address) (i:Fin z.m) (b:Bool) : Element z.S z.w 1 := (z.R.weighed z.w i b:Element z.S z.w 1)
def pTable (z:Address) (k:Fin z.ticket.names) (bits:List Bool) : Element z.S z.w 1:=
  ((⟨z.ticket,k⟩:Birth).create bits).entry
abbrev commonReq (z:Address) := (⟨z.ticket,(placement z.g.s.tag ⟨0,(Nat.zero_le _).trans_lt z.g.s.active⟩).1⟩:Birth).create []
def unary_ (z:Address) := oldUnary (commonReq z).req (weighL z) (weighR z)

theorem parts (x:Packet) (h:ℕ): (∏j:Fin x.calculation.factors,x.calculation.term h j)=
    (show x.Ring from (x.sample h).created.entry)*((∏j,blackPort (x.req h) (weighL x.1) j)*(∏j,whitePort (x.req h) (weighR x.1) j)) := by
  let m:=x.E
  let f:=x.localFactor h
  have rearrange : 1+(m+m)=(m+m)+1:=Nat.add_comm ..
  change (∏j:Fin (1+(m+m)),f j.val)=_
  rw [←(finCongr rearrange.symm).prod_comp (fun j=>f j.val)]
  change (∏j:Fin ((m+m)+1),f j.val)=_
  rw [Fin.prod_univ_succ,Fin.prod_univ_add]
  apply congrArg₂ (·*·)
  · rfl
  apply congrArg₂ (·*·) <;> apply Finset.prod_congr rfl <;> intro i _
  · have inside:i.val<x.E:=i.isLt
    change x.localFactor h (i.val+1)=_
    have e:x.edge (i.val+1)=i:=Fin.ext (by simp only [Nat.add_sub_cancel,Nat.mod_eq_of_lt inside])
    simp only [localFactor,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_pos inside,e]
    rfl
  · have inside:i.val<x.E:=i.isLt
    change x.localFactor h ((x.E+i.val)+1)=_
    have outside:¬x.E+i.val<x.E:=by omega
    have e:x.edge ((x.E+i.val)+1)=i:=Fin.ext (by simp only [Nat.add_sub_cancel,Nat.add_mod_left,Nat.mod_eq_of_lt inside])
    simp only [localFactor,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_neg outside,e]
    rfl

theorem term_at (x:Packet) (h:ℕ) :
    (∏j:Fin x.calculation.factors,x.calculation.term h j)=
    term x.birth.own (unary_ x.1) (pTable x.1) x.2 (digits x.birth.ports.length h) := by
  let b:=x.birth
  let r:=x.req h
  have compact : split b.own r.σ b.p=digits b.ports.length h := by
    apply List.ofFn_inj.mp
    rw [←port_word]
    change word b.own b.p (spread b.own b.p (MaskFile.mask b.ports.length h))=_
    rw [spread_word _ _ _ (MaskFile.size ..)]
    exact NativeBinary.low_digits .. 
  rw [parts,compact_product]
  change (show x.Ring from (x.sample h).created.entry)*(∏i,unary_ x.1 (position b.own b.p i).val (split b.own r.σ b.p i))=_
  rw [compact,mul_comm]
  apply congrArg₂ (·*·) rfl
  exact congrArg (fun bits=>(show x.Ring from (b.create bits).entry)) (NativeBinary.low_digits b.ports.length h)

theorem global (z:Address) :
    (∏k:Fin z.ticket.names,(calculation ⟨z,k⟩).all_)=
      ∑X:Fin z.g.geometry.E→Bool,(∏j,unary_ z j (X j))*∏k:Fin z.ticket.names,pTable z k
        (word (owner z.g.s.x z.g.s.y z.g.d z.g.g) k X) := by
  apply Eq.trans _ (packet_sum (owner z.g.s.x z.g.s.y z.g.d z.g.g) (unary_ z) (pTable z)).symm
  apply Finset.prod_congr rfl;intro k _
  change (∑h ∈ Finset.range (2^(birth ⟨z,k⟩).ports.length),∏j,(calculation ⟨z,k⟩).term h j)=_
  rw [←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun h _=>term_at ⟨z,k⟩ h.val)

end Paper7.DenseChild.Packet
#print axioms Paper7.DenseChild.Packet.parts
#print axioms Paper7.DenseChild.Packet.global
