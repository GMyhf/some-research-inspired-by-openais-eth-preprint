import OriginalMeasuredEdgeCount
import OriginalEdgeStep
import Paper7.NativePublicNumberArithmetic

namespace Paper7.DiagonalCompose.MeasuredEdges
open NativeDfsActive.Direct NativeDfsControl.Files
open Paper7.DiagonalCompose.GeometryRootABI
open DefinitionalCNF PermissionDiagonalOrder

theorem size_eq_clog (n : Nat) : n.size = Nat.clog 2 (n+1) := by
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    have w := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
    omega
  · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    have w := Nat.size_le.mp (show n.size ≤ n.size from le_rfl)
    omega

theorem size_print {A : Type} (raw : A → Word) (n : A → Nat)
    (p : Prints raw (fun a => tally (n a))) : Prints raw (fun a => tally (n a).size) := by
  apply (NativePublicNumbers.logarithm_from raw (fun a=>n a+1)
    (fun _=>Nat.zero_lt_succ _) p.successor).congr
  intro a
  rw [size_eq_clog]

theorem edgeCount_of_alignment (h : Signed → Problem)
    (shape : ∀ q, (h q).g.E = 2*(total q.cnf+2*(q.n+total q.cnf))) :
    Prints Signed.raw (fun q => tally (h q).g.E) :=
  exactUnpadded.congr (fun q => congrArg tally (shape q).symm)

theorem width_observers (h : Signed → Problem)
    (vshape : ∀ q, (h q).g.V = (q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf))
    (hshape : ∀ q, (h q).g.H = 1+(total q.cnf+2*(q.n+total q.cnf))) :
    Prints (request Signed.raw) (fun a : At h => tally (h a.1).g.V.size) ∧
    Prints (request Signed.raw) (fun a : At h => tally (h a.1).g.H.size) := by
  have projection : Prints (request Signed.raw) (fun a : At h => Signed.raw a.1) :=
    (copy (request Signed.raw)).first
  constructor
  · exact projection.then_ ((size_print Signed.raw _ (exactV.congr
      (fun q => congrArg tally (vshape q).symm))).reindex (fun a : At h => a.1))
  · exact projection.then_ ((size_print Signed.raw _ (exactH.congr
      (fun q => congrArg tally (hshape q).symm))).reindex (fun a : At h => a.1))

theorem ordinalHalf (h : Signed → Problem) :
    Prints (request Signed.raw) (fun a : At h => tally (a.2.val / 2)) := by
  have idx : Prints (request Signed.raw) (fun a : At h => tally a.2.val) :=
    (copy (request Signed.raw)).second
  exact NativePublicNumbers.quotient_from (request Signed.raw) (fun a : At h=>a.2.val)
    (fun _=>2) (fun _=>show 0 < (2:Nat) by decide) idx (constant _ (tally 2))

theorem ordinalParity (h : Signed → Problem) :
    Prints (request Signed.raw) (fun a : At h => [decide (a.2.val % 2 = 1)]) := by
  have idx : Prints (request Signed.raw) (fun a : At h => tally a.2.val) :=
    (copy (request Signed.raw)).second
  have twice := NativePublicNumbers.scale (request Signed.raw) 2
    (fun a : At h => a.2.val / 2) (ordinalHalf h)
  have rem := NativePublicNumbers.sub (request Signed.raw) _ _ idx twice
  apply (rem.ifEmpty (constant _ [false]) (constant _ [true])).congr
  intro a
  have remEq : a.2.val - 2 * (a.2.val / 2) = a.2.val % 2 := by
    have := Nat.mod_add_div a.2.val 2
    omega
  rw [tally,List.length_replicate,remEq]
  have small := Nat.mod_lt a.2.val (by decide : 0 < 2)
  by_cases z : a.2.val % 2 = 0
  · simp [z]
  · have one : a.2.val % 2 = 1 := by omega
    simp [one]

#print axioms ordinalParity
#print axioms size_eq_clog
#print axioms width_observers
#print axioms edgeCount_of_alignment
#print axioms ordinalHalf
end Paper7.DiagonalCompose.MeasuredEdges
