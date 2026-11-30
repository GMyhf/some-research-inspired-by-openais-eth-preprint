import MeasuredInverseClock
import Paper7.NativeValueTotalFile

namespace Paper7.DiagonalCompose.MeasuredEdges.Inverse
open NativeDfsControl NativeDfsControl.Files DefinitionalCNF PermissionDiagonalOrder
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeValueOracle

def request (a : Locate) : Word :=
  pair a.1.toSigned.raw (tally a.2.val)

theorem start_file : Prints request source := by
  exact (copy request).both (constant request (pair [] []))

theorem clause_bound (a : Locate) : (target a).1.val + 1 ≤ (source a).length+1 := by
  have h := PermissionIndexedFile.length a.1.cnf
  change a.1.toSigned.raw.length = _ at h
  have small := (target a).1.isLt
  rw [source,saved_length]
  omega

theorem finish_bound (a : Locate) : (finish a).length ≤ 8*((source a).length+1) := by
  have raw := PermissionIndexedFile.length a.1.cnf
  change a.1.toSigned.raw.length = _ at raw
  have h := (target a).1.isLt
  have slot := (target a).2.isLt
  have arity := a.1.three _ (List.getElem_mem (target a).1.isLt)
  change a.1.cnf[(target a).1].length ≤ 3 at arity
  have arity' : (target a).2.val ≤ 3 := by omega
  rw [finish,saved_length,source,saved_length]
  simp only [tally,List.length_replicate,List.length_nil]
  omega

theorem locate_finish : Prints source finish := by
  obtain ⟨Z,o,B,b,C,e,runs⟩ := native
  let A := fun n : Nat => 8*(n+1)
  let K := fun n : Nat => C*(A n+1)^e+
    (n+1)*(116*(A n+1)+28*(B*(A n+2)^b))
  have pa : PolyBound A :=
    (PolyBound.constant 8).mul (PolyBound.identity.add (PolyBound.constant 1))
  have pk : PolyBound K := by
    unfold K
    repeat' first | exact pa | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨D,d,big⟩ := pk
  apply Capped.totalize
  refine ⟨Z,o,D,d,?_⟩
  intro a
  obtain ⟨t,ht,z⟩ := runs a
  let n := (source a).length
  let L := (finish a).length
  have s : L ≤ A n := finish_bound a
  have cb : (target a).1.val+1 ≤ n+1 := clause_bound a
  have p : C*(L+1)^e ≤ C*(A n+1)^e :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have q : B*(L+2)^b ≤ B*(A n+2)^b :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have fee : 116*(L+1)+28*(B*(L+2)^b) ≤ 116*(A n+1)+28*(B*(A n+2)^b) := by omega
  have price := Nat.add_le_add p (Nat.mul_le_mul cb fee)
  have bound : t ≤ D*(n+1)^d := ht.trans (price.trans (big n))
  have row : 116*(A n+1)+28*(B*(A n+2)^b) ≤
      (n+1)*(116*(A n+1)+28*(B*(A n+2)^b)) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have radius : C*(L+1)^e+16*(B*(L+2)^b) ≤ D*(n+1)^d := by
    apply Nat.le_trans _ (big n)
    change C*(L+1)^e+16*(B*(L+2)^b) ≤
      C*(A n+1)^e+(n+1)*(116*(A n+1)+28*(B*(A n+2)^b))
    omega
  have cst : ((C*(L+1)^e+16*(B*(L+2)^b) : Nat) : Int) ≤ ((D*(n+1)^d : Nat) : Int) := by
    exact_mod_cast radius
  refine ⟨t,bound,z.1,z.2.1,z.2.2.1,?_⟩
  intro u hu i
  have rr := z.2.2.2 u hu i
  exact ⟨(neg_le_neg cst).trans rr.1,rr.2.trans cst⟩

theorem original_literal_locator :
    Prints request (fun a =>
      pair (pair a.1.toSigned.raw (tally (target a).1.val)) (tally (target a).2.val)) := by
  let final := start_file.then_ locate_finish
  exact (final.first.first.both final.second.first).both final.second.second

theorem original_projection :
    Prints request (fun a => tally (target a).1.val) ∧
    Prints request (fun a => [(Paper7.GlobalLayout.CNFPorts.lit
      (literalAt a.1 (target a))).value.2]) ∧
    Prints request (fun a => tally a.2.val) := by
  obtain ⟨c,x,j⟩ := observedOldLiteral request (fun a:Locate=>a.1) target original_literal_locator
  refine ⟨c,x, j.congr ?_⟩
  intro a
  apply congrArg tally
  change (PermissionDiagonalOrder.numbering a.1.cnf (target a)).val=a.2.val
  exact congrArg Fin.val ((PermissionDiagonalOrder.numbering a.1.cnf).apply_symm_apply a.2)

#print axioms original_projection
#print axioms finish_bound
#print axioms locate_finish
#print axioms original_literal_locator
end Paper7.DiagonalCompose.MeasuredEdges.Inverse
