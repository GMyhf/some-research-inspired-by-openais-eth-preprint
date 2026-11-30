import Paper7.QuantumSamplerPacketPricing

/-! Each ordinary callback has exactly one of the three actual return
files. The accounting distinguishes a billed fresh prefix from a saved
coin phase and counts a resolved output bit without rereading a coin. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumDyadic QuantumFairPhysical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
def Packet.pre:Packet→List Bool | .fresh_ f=>f.pre | .coin u=>u.2.pre
def Packet.used (p:Packet):=p.pre.length+p.isCoin.toNat
def credited (p:Packet):=p.hard.toNat
theorem charge_mul (p:Packet) (H:ℕ):p.charge H=credited p*H:=by
  unfold credited Packet.charge;cases p.hard <;>simp

inductive Routing (p:Packet):Type where
  | advance (f:Frame) (file:p.out=f.file) (src:f.i=p.original) (more:f.pre.length=p.pre.length+1)
      (paid:(Packet.fresh_ f).used=p.used+credited p):Routing p
  | request (z:Live) (file:p.out=ask z.file) (src:z.i=p.original) (pre:z.pre=p.pre)
      (depth:z.bits.length≤p.depth+1) (paid:∀b:Bool,(Packet.coin (b,z)).used=p.used+credited p):Routing p
  | stop (y:List Bool) (file:p.out=true::true::y) (settled:credited p=0):Routing p

def Live.nextFrame (z:Live) (b:Bool):Frame:=⟨z.i,z.pre++[b],by have lim:=z.short;simp;omega⟩

def route (p:Packet):Routing p:=by
  cases p with
  | fresh_ f=>
    by_cases short:f.pre.length<f.i.n
    · let z:=(f.node short).live
      have h:(Packet.fresh_ f).out=QuantumSamplingBranch.result (decision z) z:=dif_pos short
      have pays:credited (.fresh_ f)=1:=by simp [credited,Packet.hard,short]
      cases eq:decision z with
      | zero=>
        exact .advance (z.nextFrame false) (by rw [h,eq];rfl) rfl (by simp [Live.nextFrame,Packet.pre,z,Node.live,Frame.node])
          (by rw [pays];simp [Packet.used,Packet.pre,Packet.isCoin,Live.nextFrame,z,Node.live,Frame.node])
      | one=>
        exact .advance (z.nextFrame true) (by rw [h,eq];rfl) rfl (by simp [Live.nextFrame,Packet.pre,z,Node.live,Frame.node])
          (by rw [pays];simp [Packet.used,Packet.pre,Packet.isCoin,Live.nextFrame,z,Node.live,Frame.node])
      | more=>exact .request z (by rw [h,eq];rfl) rfl rfl (Nat.zero_le _) (fun b=>by rw [pays];rfl)
    · exact .stop f.pre (dif_neg short) (by simp [credited,Packet.hard,short])
  | coin v=>
    let z:=addCoin v.1 v.2
    have h:(Packet.coin v).out=QuantumSamplingBranch.result (decision z) z:=rfl
    cases eq:decision z with
    | zero=>
      exact .advance (z.nextFrame false) (by rw [h,eq];rfl) rfl (by simp [Live.nextFrame,Packet.pre,z,addCoin])
        (by simp [Packet.used,Packet.pre,Packet.isCoin,credited,Packet.hard,Live.nextFrame,z,addCoin])
    | one=>
      exact .advance (z.nextFrame true) (by rw [h,eq];rfl) rfl (by simp [Live.nextFrame,Packet.pre,z,addCoin])
        (by simp [Packet.used,Packet.pre,Packet.isCoin,credited,Packet.hard,Live.nextFrame,z,addCoin])
    | more=>exact .request z (by rw [h,eq];rfl) rfl rfl (by simp [Packet.depth,z,addCoin]) (fun _=>rfl)

theorem used_bound (p:Packet):p.used+credited p≤p.original.n:=by
  cases p with
  | fresh_ f=>
    by_cases short:f.pre.length<f.i.n
    · simp only [Packet.used,Packet.pre,Packet.isCoin,credited,Packet.hard,decide_eq_true short,Bool.toNat_true,Bool.toNat_false,
        Nat.add_zero,Packet.original];omega
    · simpa [Packet.used,Packet.pre,Packet.isCoin,credited,Packet.hard,short,Packet.original] using f.within
  | coin v=>have h:=v.2.short;change v.2.pre.length+1+0≤v.2.i.n;omega
theorem fee_bound (x y:List Bool) (t:ℕ):fee x y t+6≤120*(x.length+y.length+1)+28*t:=by
  simp only [fee,callPrice,sweepTime,width,source_length,List.length_cons];omega
theorem room_bound (x y:List Bool) (W:ℕ):max (room x y W) 6≤120*(x.length+y.length+1)+16*W:=by
  simp only [room,sweepTime,width,source_length,List.length_cons];omega
#print axioms route
#print axioms fee_bound
end Paper7.QuantumSamplingBranch
end
