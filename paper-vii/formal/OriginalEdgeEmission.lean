import GeometryRootABI
import Paper7.NativeDfsNumberedField
import Paper7.NativeDfsOriginalIncidences

/-! Original endpoint input, not a packet-seat file. The existing
ordinary numbered-field writer handles the physical MSB serialization.
The output remains in original (Y,X) flag order. -/
namespace Paper7.DiagonalCompose.GeometryRootABI
open NativeDfsActive NativeDfsActive.Direct NativeDfsControl.Files
open NativePhysicalSlots.File NativeGraphTrial
open CircuitEncoding.Code

abbrev At {A : Type u} (h : A → Problem) := (x : A) × Fin (h x).g.E

def request {A : Type u} (raw : A → Word) {h : A → Problem} (a : At h) : Word :=
  pair (raw a.1) (tally a.2.val)

theorem edge_row_eq (g : OriginalGraph) (e : Fin g.E) :
    edgeRow (endpoints g.x g.y) g.Y g.X e.val =
      field g.V.size (g.x e).val ++
      (field g.H.size (g.y e).val ++ [g.Y e,g.X e]) := by
  simp only [edgeRow, edgeIndex, bitAt, dif_pos e.isLt, endpoints, if_true]
  simp

/-- Uniform one-row physical emitter on the actual raw-plus-ordinal
request. No preencoded row is a premise; the remaining inputs are unary
numerical observers and the two source flag-bit observers. -/
theorem row_printer {A : Type u} (raw : A → Word) (h : A → Problem)
    (leftWidth : Prints (request raw) (fun a : At h => tally (h a.1).g.V.size))
    (rightWidth : Prints (request raw) (fun a : At h => tally (h a.1).g.H.size))
    (leftId : Prints (request raw) (fun a : At h => tally ((h a.1).g.x a.2).val))
    (rightId : Prints (request raw) (fun a : At h => tally ((h a.1).g.y a.2).val))
    (flagY : Prints (request raw) (fun a : At h => [(h a.1).g.Y a.2]))
    (flagX : Prints (request raw) (fun a : At h => [(h a.1).g.X a.2])) :
    Prints (request raw) (fun a : At h =>
      edgeRow (endpoints (h a.1).g.x (h a.1).g.y) (h a.1).g.Y (h a.1).g.X a.2.val) := by
  have wx := binaryId (request raw) (fun a : At h => (h a.1).g.V.size)
    (fun a => ((h a.1).g.x a.2).val) leftWidth leftId
    (fun a => ((h a.1).g.x a.2).isLt.trans (Nat.size_le.mp le_rfl))
  have wy := binaryId (request raw) (fun a : At h => (h a.1).g.H.size)
    (fun a => ((h a.1).g.y a.2).val) rightWidth rightId
    (fun a => ((h a.1).g.y a.2).isLt.trans (Nat.size_le.mp le_rfl))
  exact (wx.append (wy.append (flagY.append flagX))).congr
    (fun a => (edge_row_eq (h a.1).g a.2).symm)

/-- Existing frozen five-parameter ingress can be reused if scale and
maximum-degree hypotheses of that exact ingress are certified. It does
not reconstruct arbitrary interpolation scale from the edge count. -/
theorem five_parameter_joint {A : Type u} (raw : A → Word)
    (job : A → NativeDfsActive.History.Raw.Input) (head : A → Word)
    (original : Prints raw (fun a => (job a).source))
    (reader : Prints raw head) :
    Prints raw (fun a => pair (job a).job.source (head a)) :=
  (original.then_ (NativeDfsActive.History.Raw.complete.reindex job)).both reader

#print axioms edge_row_eq
#print axioms row_printer
#print axioms five_parameter_joint
end Paper7.DiagonalCompose.GeometryRootABI
