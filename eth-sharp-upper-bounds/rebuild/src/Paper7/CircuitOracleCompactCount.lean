import Paper7.CircuitOracleCoordinates

/-! Exact cardinality with binary-declared unused inputs. The actual
compact table has enough physical argument records to list every
coordinate it retains, even if there are no gates. -/

namespace Paper7.CircuitLanguages.Relativized.Gates.Coordinates
open SharedCircuit

def slots : Op w n→ℕ
  | .ordinary _ => 2
  | .ask p => p.length

def portCount : {n : ℕ}→Program (Op w) n→ℕ
  | _,.empty => 0
  | _,.push p g => portCount p+slots g

theorem names_fit (p : Program (Op w) n) : (allNames p).length≤portCount p := by
  induction p with
  | empty => rfl
  | push p g ih =>
    have gateNodes : (names g).length≤slots g := by
      cases g with
      | ordinary o => exact CircuitEncoding.gateNames_bound o
      | ask ls => exact List.length_filterMap_le _ _
    exact (List.length_append ..).le.trans (Nat.add_le_add ih gateNodes)

theorem dict_fit (c : Circuit w) : (dict c).length≤portCount c.table+1 := by
  have bound := (List.dedup_sublist (allNames c.table++CircuitEncoding.outputNames c.output)).length_le
  rw [List.length_append] at bound
  have out : (CircuitEncoding.outputNames c.output).length≤1 := by cases c.output <;> simp [CircuitEncoding.outputNames]
  exact bound.trans (Nat.add_le_add (names_fit c.table) out)

theorem same_slots (D : List (Fin w)) (g : Op w n) (u : ∀i∈names g,i∈D) :
    slots (gate D g u)=slots g := by cases g <;> simp [slots,gate]

theorem same_ports (D : List (Fin w)) (p : Program (Op w) n) (u : ∀i∈allNames p,i∈D) :
    portCount (table D p u)=portCount p := by
  induction p with
  | empty => rfl
  | push p g ih => simp only [table,portCount,ih,same_slots]

theorem port_file (B : ℕ) (p : Program (Op w) n) : portCount p≤(File.records B p).length := by
  induction p with
  | empty => rfl
  | push p g ih =>
    have per : slots g≤(File.gate B g).length := by
      cases g with
      | ordinary o =>
        simp [slots,File.gate,CircuitEncoding.Code.put_length]; omega
      | ask ls => simp [slots,File.gate,Fields.unary]; omega
    rw [File.records,List.length_append,portCount,Nat.add_comm]
    exact Nat.add_le_add per ih

theorem normalized (c : Circuit w) : (dict c).length≤(File.write (compact c)).length := by
  let C := compact c
  have n : portCount C.table=portCount c.table := same_ports .. 
  have space := port_file (CircuitEncoding.Code.width (dict c).length C.gates) C.table
  have cost := dict_fit c
  change _≤(File.write C).length
  simp only [File.write,List.length_append,Fields.unary,List.length_cons,List.length_nil,List.length_replicate]
  omega

abbrev Accept (c : Circuit w) (A : Word→Bool) := {x : Fin w→Bool // c.value A x=true}

noncomputable def fibers (c : Circuit w) (A : Word→Bool) :
    Accept c A ≃ Accept (compact c) A × ({i : Fin w // i∉dict c}→Bool) where
  toFun x := (⟨x.val∘(dict c).get,(exact c A x.val).trans x.property⟩,fun j => x.val j.val)
  invFun z :=
    let x := CircuitEncoding.merge (dict c) z.1.val z.2
    ⟨x,by
      rw [←exact c A x]
      have collapse : x∘(dict c).get=z.1.val := funext (CircuitEncoding.merge_used _ (List.nodup_dedup _) _ _)
      rw [collapse]
      exact z.1.property⟩
  left_inv x := Subtype.ext (CircuitEncoding.merge_parts ..)
  right_inv z := Prod.ext (Subtype.ext (funext (CircuitEncoding.merge_used _ (List.nodup_dedup _) _ _)))
    (funext (CircuitEncoding.merge_unused (dict c) z.1.val z.2))

theorem exact_count (c : Circuit w) (A : Word→Bool) : Nat.card (Accept c A)=Nat.card (Accept (compact c) A)*2^(w-(dict c).length) := by
  classical
  have unused : Nat.card {i : Fin w // i∉dict c}=w-(dict c).length := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_fin,
      Fintype.card_congr (CircuitEncoding.usedEquiv (dict c) (List.nodup_dedup _)),Fintype.card_fin]
  rw [Nat.card_congr (fibers c A),Nat.card_prod,Nat.card_fun,unused,show Nat.card Bool=2 by simp]

theorem satisfiable (c : Circuit w) (A : Word→Bool) : (∃x,c.value A x=true) ↔ ∃y,(compact c).value A y=true := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨_,(exact c A x).trans h⟩
  · rintro ⟨y,h⟩
    let x := (fibers c A).symm (⟨y,h⟩,fun _ => false)
    exact ⟨x.val,x.property⟩

end Paper7.CircuitLanguages.Relativized.Gates.Coordinates
#print axioms Paper7.CircuitLanguages.Relativized.Gates.Coordinates.normalized
#print axioms Paper7.CircuitLanguages.Relativized.Gates.Coordinates.exact_count
