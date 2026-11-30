import Paper7.DenseCreationScan

/-! The same immutable archive supplies every precision. Source words
are reconstructed exactly before truncation, an odd integer inverse is
computed by Newton iteration and the original scalar lives in the
actual characteristic-2^w extension ring. -/
noncomputable section
namespace Paper7.DenseCreation
open DenseMarginalFile NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.RingFiles
open MainUniform MainUniform.Numbers ProductContraction FinitePrecision
open scoped BigOperators
attribute [local irreducible] Computes Prints

theorem retarget {α : Type} {src : α→Files.Word} (p w : α→ℕ) (z : α→ℤ) (old : Words.Out src p z)
    (pf : N src p) (wf : N src w) (fit : ∀u,0≤z u ∧ z u < (2:ℤ)^p u) : Words.Out src w z := by
  let par := fun u => (⟨p u,0,w u⟩ : Window)
  have hd := pf.both ((const src 0).both (wf.both (constant src []).computes))
  have wr := (hd.both old).then_ (Window.exact_word.reindex (fun u => (par u,z u)))
  apply wr.congr
  intro u
  have h : (lifted (p u) (z u):ℤ)=z u := by
    rw [lifted,ZMod.val_intCast,Int.emod_eq_of_lt (fit u).1]
    exact_mod_cast (fit u).2
  simp only [Function.comp_apply,par,divided,pow_zero,Int.ediv_one,h,DenseMarginalFile.scalar]

theorem as_element {α : Type} {src : α→Files.Word} (s w : α→ℕ) (z : α→ℤ)
    (sf : N src s) (wf : N src w) (raw : Words.Out src w z) :
    DensePacketRing.Out src s w (fun _ => 1) (fun u => (z u:Element (s u) (w u) 1)) :=
  ((sf.both (wf.both (constant src []).computes)).both raw).then_
    (Scalar.ordinary.computes.reindex (fun u => (⟨s u,w u,z u⟩ : Scalar)))

theorem reciprocal (s w : ℕ) (z : ℤ) (odd : Odd z) :
    (Newton.iter z (Newton.rounds w) : Element s w 1)=Ring.inverse (z : Element s w 1) := by
  let R := Element s w 1
  let y := Newton.iter z (Newton.rounds w)
  have eq_ : (z : R)*(y:R)=1 := by
    have h := Newton.inverse w z odd
    have toRing := congrArg (fun v : FinitePrecision.Word w => (v.val : R)) h
    change (((z*y : ℤ) : FinitePrecision.Word w).val : R) = ((1:FinitePrecision.Word w).val : R) at toRing
    rw [cast_word s w (z*y)] at toRing
    have one_ : (((1:FinitePrecision.Word w).val):R)=1 := by simpa only [Int.cast_one] using cast_word s w 1
    rw [one_,Int.cast_mul] at toRing
    exact toRing
  have unit := isUnit_of_mul_eq_one (z:R) (y:R) eq_
  calc (y:R) = (y:R)*((z:R)*Ring.inverse (z:R)) := by rw [Ring.mul_inverse_cancel _ unit,mul_one]
       _ = Ring.inverse (z:R) := by rw [←mul_assoc,mul_comm (y:R) _,eq_,one_mul]

namespace SideInput
variable {α : Type} {src : α→Files.Word} (s : α→SideInput) (w : α→ℕ)
private theorem header (file : Computes src (archive ∘ s)) (i : Fin 4) :
    N src (fun x => (![ (s x).H, (s x).b,(s x).m,(s x).side.vertices] : Fin 4→ℕ) i) :=
  file.first.then_ (tuple_field (fun x => ![(s x).H,(s x).b,(s x).m,(s x).side.vertices]) i).computes

theorem vertex_record (v : (u:α)→Fin (s u).side.vertices) (file : Computes src (archive ∘ s))
    (id_ : N src (fun u => (v u).val)) : Computes src (fun u => (s u).vertex (v u)) :=
  ClausePrefix.Raw.getFin (fun u => (s u).vertex) v file.second.first id_

theorem marginal (j : (u:α)→Fin (s u).m) (b : Bool) (file : Computes src (archive ∘ s))
    (index : N src (fun u => (j u).val)) (wf : N src w) :
    Words.Out src w (fun u => (s u).unary (j u) (if b then 1 else 0)) := by
  have rec_ := ClausePrefix.Raw.getFin (fun u => (s u).edge) j file.second.second index
  apply retarget (H ∘ s) w _ _ (header s file 0) wf
    (fun u => ⟨((s u).unary_sizes _ _).1,(s u).unary_fits _ _⟩)
  cases b
  · exact rec_.first
  · exact rec_.second

def vertexWeight (u : SideInput) (w : ℕ) (v : Fin u.side.vertices) :=
  (2:ℤ)^u.b * Newton.iter (u.total_ v) (Newton.rounds w) ^ (u.side.arity v-1)
def sideWeight (u : SideInput) (w : ℕ) := ∏ v,u.vertexWeight w v

theorem weight (file : Computes src (archive ∘ s)) (wf : N src w) (pos : ∀u,0<w u) :
    Words.Out src w (fun u => (s u).sideWeight (w u)) := by
  let n := fun x => (s x).side.vertices
  let k := SumDispatch.key src (n:=n)
  let side_ := fun z : SumDispatch.Item n => s z.1
  let bits := w ∘ Sigma.fst (β:=fun x => Fin (n x))
  have old := (copy k).computes.first
  have ar := old.then_ (file.reindex Sigma.fst)
  have wid := old.then_ (wf.reindex Sigma.fst)
  have row := vertex_record side_ Sigma.snd ar (SumDispatch.ordinal src n)
  have tot := retarget (H ∘ side_) bits (fun z => (side_ z).total_ z.2) row.second (header side_ ar 0) wid
    (fun z => ⟨((side_ z).integer_sizes _).1,(side_ z).total_fits _⟩)
  have one_ := Words.nat_word k bits (fun _ => 1) (fun z => Nat.one_lt_two_pow (pos z.1).ne') wid (const k 1)
  have two_ : Words.Out k bits (fun _ => 2) := Words.arithmetic k bits _ _ .add one_ one_
  have rounds := Schedule.log_ k (fun z => bits z+1) (fun _ => Nat.succ_pos _) (plus wid (const k 1))
  let job := fun z : SumDispatch.Item n => (⟨bits z,pos z.1,(side_ z).total_ z.2⟩ : Newton.Job)
  have start : Computes k (Newton.Job.file ∘ job) := wid.both (rounds.both (tot.both (two_.both one_)))
  have inv := start.then_ (Newton.Job.computed.reindex job)
  have invp := power_file k bits _ _ (fun z => pos z.1) wid (minus row.first (const k 1)) inv
  have public_ := power_file k bits _ _ (fun z => pos z.1) wid (header side_ ar 1) two_
  exact product_file src w n (fun u j => (s u).vertexWeight (w u) j) pos wf (header s file 3)
    (Words.arithmetic k bits _ _ .mul public_ invp)

end SideInput
end Paper7.DenseCreation
#print axioms Paper7.DenseCreation.SideInput.weight
#print axioms Paper7.DenseCreation.SideInput.marginal
#print axioms Paper7.DenseCreation.reciprocal
