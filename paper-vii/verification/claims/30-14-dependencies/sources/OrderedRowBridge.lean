import BackendScalar
import CollapsedNetwork
import Paper7.NativeDfsRootDirectFile

/-! Exact finite-row transport to the already verified direct enumerator.
Both endpoint maps cover all vertices, including isolated factors, and row
semantics are required on the actual source-order words for every mask. -/
noncomputable section
namespace Paper7.DiagonalCompose
open NativeDfsActive.Direct NativeDfsLeaf NativeDfsLeaf.OwnerFile NativeDfsControl
open CircuitLanguages Preparation ReductionLanguages
open scoped BigOperators

abbrev orderedPorts {E V : Nat} (own : Fin E → Fin V) (i : Fin V) (s : Fin E → Bool) :=
  NativeDfsNetwork.PortWords.word own i s

structure OrderedRows (h : Problem) (N : NativeNetwork.Net (FinitePrecision.Word h.g.p)) where
  wire : Fin h.g.E ≃ N.E
  left : Fin h.g.V ≃ N.V
  right : Fin h.g.H ≃ N.W
  left_owner : ∀e, N.left (wire e)=left (h.g.x e)
  right_owner : ∀e, N.right (wire e)=right (h.g.y e)
  left_entry : ∀s i,
    h.entry (Fin.castAdd h.g.H i) (orderedPorts h.g.x i s) 0 =
      N.lval (left i) (fun e => s (wire.symm e))
  right_entry : ∀s i,
    h.entry (Fin.natAdd h.g.V i) (orderedPorts h.g.y i s) 0 =
      N.rval (right i) (fun e => s (wire.symm e))

theorem ordered_contraction (h : Problem) (N : NativeNetwork.Net (FinitePrecision.Word h.g.p))
    (ports : OrderedRows h N) : Problem.scalarContraction h = NativeNetwork.contraction N := by
  classical
  let assn := ports.wire.arrowCongr (Equiv.refl Bool)
  unfold Problem.scalarContraction NativeNetwork.contraction
  rw [←assn.sum_comp]
  apply Finset.sum_congr (Finset.ext (fun a => by simp))
  intro s _
  apply congrArg₂ (·*·)
  · rw [←ports.left.prod_comp]
    apply Finset.prod_congr (Finset.ext (fun a => by simp))
    intro v _
    change h.entry (Fin.castAdd h.g.H v)
      (portTable h.g.x v (fun e=>s e.val)) 0 = _
    rw [port_table]
    exact ports.left_entry s v
  · rw [←ports.right.prod_comp]
    apply Finset.prod_congr (Finset.ext (fun a => by simp))
    intro v _
    change h.entry (Fin.natAdd h.g.V v)
      (portTable h.g.y v (fun e=>s e.val)) 0 = _
    rw [port_table]
    exact ports.right_entry s v


/-- Left and right tags are not assumed: they follow from the genuine
combined vertex index and the root's measured V boundary. -/
theorem ask_left_is (h : Problem) (s : Fin h.g.E → Bool) (i : Fin h.g.V) :
    (Query.mk h.geom s (Fin.castAdd h.g.H i)).ports = orderedPorts h.g.x i s := by
  let q := Query.mk h.geom s (Fin.castAdd h.g.H i)
  change q.ports = _
  have ql : q.left = true := by
    change decide ((Fin.castAdd h.g.H i).val < h.g.V) = true
    exact decide_eq_true i.isLt
  unfold Query.ports Query.spin
  rw [ql]
  change selected false h.g.x h.g.y i.val s = _
  exact left_ports h.g.x h.g.y i s

theorem ask_right_is (h : Problem) (s : Fin h.g.E → Bool) (i : Fin h.g.H) :
    (Query.mk h.geom s (Fin.natAdd h.g.V i)).ports = orderedPorts h.g.y i s := by
  let q := Query.mk h.geom s (Fin.natAdd h.g.V i)
  change q.ports = _
  have ql : q.left = false := by
    change decide (h.g.V + i.val < h.g.V) = false
    exact decide_eq_false_iff_not.mpr (by omega)
  unfold Query.ports Query.spin
  rw [ql]
  change selected true h.g.x h.g.y (h.g.V + i.val - h.g.V) s = _
  rw [Nat.add_sub_cancel_left]
  exact right_ports h.g.x h.g.y i s

theorem dispatch_valid (h : Problem) (D : Decider) (d : Fin D.k) (T W : Nat)
    (leftRun : ∀s (i : Fin h.g.V),
      let v := Fin.castAdd h.g.H i
      let b := orderedPorts h.g.x i s
      ∃t ≤ T, FileCall.Returns D d (Fields.word (h.ask v b))
        (Fields.word (PermissionCoordinateInput.words h.g.p h.g.ell (h.entry v b))) t W)
    (rightRun : ∀s (i : Fin h.g.H),
      let v := Fin.natAdd h.g.V i
      let b := orderedPorts h.g.y i s
      ∃t ≤ T, FileCall.Returns D d (Fields.word (h.ask v b))
        (Fields.word (PermissionCoordinateInput.words h.g.p h.g.ell (h.entry v b))) t W) :
    h.valid D d T W := by
  intro s i
  refine Fin.addCases (motive:=fun i=> let b:=(Query.mk h.geom s i).ports
    ∃t≤T,FileCall.Returns D d (Fields.word (h.ask i b))
      (Fields.word (PermissionCoordinateInput.words h.g.p h.g.ell (h.entry i b))) t W) ?_ ?_ i
  · intro j
    dsimp only
    have eq : (Query.mk h.geom s (Fin.castAdd h.geom.H j)).ports = orderedPorts h.g.x j s := ask_left_is h s j
    rw [eq]
    exact leftRun s j
  · intro j
    dsimp only
    have eq : (Query.mk h.geom s (Fin.natAdd h.geom.V j)).ports = orderedPorts h.g.y j s := ask_right_is h s j
    rw [eq]
    exact rightRun s j

theorem charged_ordered_value (LD : Decider) (lo : Fin LD.k) :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : Nat,
    ∀ (h : Problem) (T W : Nat), h.valid LD lo T W →
      h.g.ell=1 →
      ∀ (N : NativeNetwork.Net (FinitePrecision.Word h.g.p)),
      OrderedRows h N →
      let P := C*(h.source.length+1)^e
      ∃ t ≤ (2^h.g.E+1)*(P+784*(h.g.V+h.g.H+1)*T),
        FileCall.Returns D o (Fields.word h.source)
          (Fields.word (NativeBinary.encode h.g.p (NativeNetwork.contraction N))) t (P+256*W) := by
  obtain ⟨D,o,C,e,eval⟩ := NativeDfsActive.Direct.ordinary LD lo
  refine ⟨D,o,C,e,?_⟩
  intro h T W valid one N ord
  obtain ⟨t,ht,run_⟩ := eval h T W valid
  rw [direct_scalar_answer h one, ordered_contraction h N ord] at run_
  exact ⟨t,ht,run_⟩

#print axioms ordered_contraction
#print axioms ask_left_is
#print axioms ask_right_is
#print axioms dispatch_valid
#print axioms charged_ordered_value
end Paper7.DiagonalCompose
