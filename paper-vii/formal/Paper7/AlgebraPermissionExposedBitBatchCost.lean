import Paper7.AlgebraPermissionExposedBitCost
import Paper7.AlgebraPermissionExposedDeclaredReduction

/-! Total byte price if every single-bit query repeats its complete
signed instance and physical seat table in the standard address.
The bound uses the clock of the actual shared-input printer. -/
namespace Paper7.PermissionExposedBitBatchCost
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedDoubleWire PermissionTransferRank PermissionTransferTables
  PermissionExposedBitCost CircuitLanguages Preparation ReductionLanguages
open scoped Classical
attribute [local instance] Classical.propDecidable
def cost (n:ℕ):=n*(6*n+8)
theorem increasing {a b:ℕ} (fit:a≤b):cost a≤cost b:=Nat.mul_le_mul fit (Nat.add_le_add_right (Nat.mul_le_mul_left 6 fit) 8)
theorem combined (xs:List α) (printed expanded:α→List Bool)
    (one:∀u,(expanded u).length≤cost (printed u).length):
    (xs.flatMap expanded).length≤cost (xs.flatMap printed).length:=by
  induction xs with
  | nil=>simp [cost]
  | cons u xs ih=>
    rw [List.flatMap_cons,List.length_append,List.flatMap_cons,List.length_append]
    let a:=(printed u).length;let b:=(xs.flatMap printed).length
    apply (Nat.add_le_add (one u) ih).trans
    change a*(6*a+8)+b*(6*b+8)≤(a+b)*(6*(a+b)+8)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

variable {n:ℕ} (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3)
local notation "h" => Fintype.card (Position F)
noncomputable def samples:List (Sample h):=if h=0 then [] else if []∈F then [] else (List.finRange (nrow h)).map (axes h)
noncomputable def complete (p P dt:ℕ):=(samples F).flatMap fun u=>expanded F small three u p P dt
theorem issued (p P dt:ℕ):PermissionExposedBitQueries.batch F small three p P dt=
    (samples F).map (fun u=>PermissionExposedBitQueries.item F small three u p P dt):=by
  rw [PermissionExposedBitQueries.batch,samples]
  by_cases z:h=0
  · rw [if_pos z,if_pos z,List.map_nil]
  rw [if_neg z,if_neg z]
  by_cases bad:[]∈F
  · rw [if_pos bad,if_pos bad,List.map_nil]
  rw [if_neg bad,if_neg bad,List.map_map];rfl
theorem bound (p P dt:ℕ):(complete F small three p P dt).length≤cost
    ((PermissionExposedBitQueries.batch F small three p P dt).flatMap wire).length:=by
  rw [issued,List.flatMap_map]
  exact combined (samples F) _ _ (fun u=>source_fee F small three u p P dt)

theorem fixed_fee (p P dt:ℕ):∃D e:ℕ,∀(n:ℕ) (F:CNF (Fin n)) (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀c∈F,c.length≤3),
    (complete F small three p P dt).length≤D*((PermissionExposedAutomaticLayout.source F).1+1)^e:=by
  obtain ⟨Q,o,f,C,b,clock,out⟩:=PermissionExposedDeclaredReduction.issued p P dt
  let L:=fun a:ℕ=>a+C*(a+1)^b
  have polynomial:PolyBound (fun a=>cost (L a)):=by
    have fit:PolyBound L:=PolyBound.add PolyBound.identity (PolyBound.mul (PolyBound.constant C)
      (PolyBound.pow (PolyBound.add PolyBound.identity (PolyBound.constant 1)) b))
    exact PolyBound.mul fit (PolyBound.add (PolyBound.mul (PolyBound.constant 6) fit) (PolyBound.constant 8))
  obtain ⟨D,e,cap⟩:=polynomial
  refine ⟨D,e,?_⟩;intro n F small three
  let x:=PermissionExposedAutomaticLayout.source F
  have real:=out n F small three
  have size:=congrArg List.length real
  rw [Fields.bits,List.length_ofFn] at size
  exact ((bound F small three p P dt).trans (increasing (size ▸ Decoder.size (clock x)))).trans (cap x.1)

#print axioms fixed_fee
end Paper7.PermissionExposedBitBatchCost
