import Paper7.NativeDfsExtensionHistory
import Paper7.NativeDfsOriginRingWords
import Paper7.NativeDfsRootDirect
/-! The extension-valued input tensors have a fixed integral lift in each
original source slot. At their creation precision every one of their
coordinates is recovered exactly. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History
open NativeDfsLeaf NativeNetwork PermissionJetRingRegisters NativeOrder
open Polynomial NativeFinite
open scoped Polynomial

def Input.net (h : Input g) (n : Node) (tr : Trace g n) : Net (Coeff h.profile.f 1) :=
  fromPorts n.graph.x n.graph.y (fun v=>h.value n tr (Fin.castAdd n.graph.H v))
    (fun v=>h.value n tr (Fin.natAdd n.graph.V v))
def Input.result (h : Input g) (n : Node) (tr : Trace g n) :=
  Placed.reduceAt h.profile.f n.p 1 (contraction (h.net n tr))
def Input.bytes (h : Input g) (n : Node) (tr : Trace g n) := data h.profile.toProfile (h.result n tr)
def Input.problem (h : Input g) : Net (Element h.profile.toProfile g.p) :=
  fromPorts g.x g.y (fun v=>h.native (Fin.castAdd g.H v)) (fun v=>h.native (Fin.natAdd g.V v))

theorem original_operand (p : BinaryProfile) (w : ℕ) (x : Element p.toProfile w) :
    NativeDfsLeaf.FrozenInput.canonical p.f p.monic p.deg w x=x := by
  apply Placed.array_injective p.f p.monic p.deg
  intro i j
  rw [NativeDfsLeaf.FrozenInput.coordinate,ZMod.natCast_zmod_val]

theorem Input.root_result (h : Input g) : h.result g.start.node (initial g)=contraction h.problem := by
  unfold Input.result Input.net Input.problem
  rw [Direct.map_network]
  apply congrArg contraction
  apply congrArg₂ (fromPorts g.x g.y)
  · funext v bs
    change Placed.reduceAt h.profile.f g.p 1 (Placed.birthIntegral _ _ h.profile.deg (h.native _ bs))=_
    rw [Placed.birth_reduced,original_operand]
    rfl
  · funext v bs
    change Placed.reduceAt h.profile.f g.p 1 (Placed.birthIntegral _ _ h.profile.deg (h.native _ bs))=_
    rw [Placed.birth_reduced,original_operand]
    rfl

theorem Input.full_root_word (h : Input g) : h.bytes g.start.node (initial g)=
    PermissionCoordinateInput.words g.p h.profile.e (fun i=>array h.profile.f h.profile.monic h.profile.deg
      (contraction h.problem) 0 i) := by
  rw [Input.bytes,h.root_result,encoded]
  rfl

theorem Input.coordinate_file (h : Input g) : (h.bytes g.start.node (initial g)).length=h.profile.e*g.p :=
  bit_length .. 

end Paper7.NativeDfsExtension
