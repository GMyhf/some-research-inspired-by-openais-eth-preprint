import T2LeftNeutralPad
import NativeModeUnadvised

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsControl.Files NativeDfsControl.Archive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeBucket.Width.NativeModeMetadata (Environment rightConfig)
open NativeVertexIngress (Packet)

def neutralLeftPacket (p d : Nat) : Packet :=
  let l := padLeftJob p d false
  ⟨false,l.g.n,l.g.bank,l.config⟩

def neutralRightPacket (p ell : Nat) : Packet :=
  let r := padRightJob p ell false
  ⟨true,r.g.n,r.g.bank,rightConfig r⟩

private def tests : List Bool := book (padLeftJob 0 0 false).script.frames
private def leftGroup : List Bool := (padLeftJob 0 0 false).g.bank
private def rightGroup : List Bool := (padRightJob 0 0 false).g.bank
private def variableBank : List Bool := (padRightJob 0 0 false).bank

theorem left_packet_form (p d : Nat) :
    (neutralLeftPacket p d).bytes =
      pair [false] (pair (tally 1) (pair leftGroup
        (pair (tally 2) (pair (tally 0)
          (pair tests (pair (tally p) (pair (tally d) (tally 0)))))))) := rfl

theorem right_packet_form (p ell : Nat) :
    (neutralRightPacket p ell).bytes =
      pair [true] (pair (tally 1) (pair rightGroup
        (pair (tally 2) (pair variableBank (pair (tally p) (tally ell)))))) := rfl

/-- Fresh left neutral vertices are serialized from the real receipt's p and ell.
    All other fields are fixed by the one-wire neutral gadget, not by advice. -/
theorem actual_neutral_left_packet :
    Prints Environment.five_source (fun a=>(neutralLeftPacket a.p a.d).bytes) := by
  let src := Environment.five_source
  let read := copy src
  have p : Prints src (fun a=>tally a.p) := read.first.first
  have len : Prints src (fun a=> true::tally a.d) := by
    apply read.first.second.congr
    intro a
    simp [tally,List.replicate_succ]
  have d := len.then_ (dropOne (fun _=>true) (fun a : Environment=>tally a.d))
  let field := fun (val : List Bool) => constant src val
  have result := (field [false]).both ((field (tally 1)).both ((field leftGroup).both
    ((field (tally 2)).both ((field (tally 0)).both ((field tests).both
      (p.both (d.both (field (tally 0)))))))))
  exact result.congr (fun a=>(left_packet_form a.p a.d).symm)

/-- The same original file yields the exact fresh right neutral packet. -/
theorem actual_neutral_right_packet :
    Prints Environment.five_source (fun a=>(neutralRightPacket a.p (a.d+1)).bytes) := by
  let src := Environment.five_source
  let read := copy src
  have p : Prints src (fun a=>tally a.p) := read.first.first
  have ell : Prints src (fun a=>tally (a.d+1)) := read.first.second
  let field := fun (val : List Bool) => constant src val
  have result := (field [true]).both ((field (tally 1)).both ((field rightGroup).both
    ((field (tally 2)).both ((field variableBank).both (p.both ell)))))
  exact result.congr (fun a=>(right_packet_form a.p (a.d+1)).symm)

#print axioms left_packet_form
#print axioms right_packet_form
#print axioms actual_neutral_left_packet
#print axioms actual_neutral_right_packet
end SharpETH.Compact.NeutralPadding

