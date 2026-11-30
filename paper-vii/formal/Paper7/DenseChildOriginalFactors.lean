import Paper7.DenseCreationOwnership
import Paper7.DensePacketOriginalNode

/-! Put the original retained vertex scalar on its actual numbered port
zero. Each retained old vertex has precisely one such port. This allows
the original child to use only unary entries in its packet-local scans. -/
noncomputable section
namespace Paper7.DenseCreation.SideInput
open DenseMarginalFile NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf.RingFiles MainUniform MainUniform.Numbers ProductContraction CreatedFactors FinitePrecision
open scoped BigOperators
attribute [local irreducible] Computes Prints

def fullSource (u : SideInput) := pair u.source u.archive
def flagged (u : SideInput) (j : Fin u.m) := decide ((u.side.port j).2.val=0)
def weighed (u : SideInput) (w : ℕ) (e : Fin u.m) (x : Bool) :=
  u.unary e (bit x) * (if u.flagged e then u.vertexWeight w (u.side.owner e) else 1)

theorem stored : Computes source fullSource := (copy source).computes.both computed

theorem one_weight {α : Type} {src : α→Files.Word} (u : α→SideInput) (w : α→ℕ) (v : (x : α)→Fin (u x).side.vertices)
    (f : Computes src (archive ∘ u)) (id_ : N src (fun x=>(v x).val))
    (width : N src w) (positive : ∀x,0<w x) : Words.Out src w (fun x=>(u x).vertexWeight (w x) (v x)) := by
  let header_:=fun i : Fin 4=>f.first.then_ (tuple_field (fun x=> ![(u x).H,(u x).b,(u x).m,(u x).side.vertices]) i).computes
  have row:=vertex_record u v f id_
  have total:=retarget (H ∘ u) w (fun x=>(u x).total_ (v x)) row.second (header_ 0) width
    (fun x=>⟨((u x).integer_sizes _).1,(u x).total_fits _⟩)
  have one_:=Words.nat_word src w (fun _=>1) (fun x=>Nat.one_lt_two_pow (positive x).ne') width (const src 1)
  have two_:Words.Out src w (fun _=>2):=Words.arithmetic src w _ _ .add one_ one_
  have rounds:=Schedule.log_ src (fun x=>w x+1) (fun _=>Nat.succ_pos _) (plus width (const src 1))
  let j:=fun x=>(⟨w x,positive x,(u x).total_ (v x)⟩ : Newton.Job)
  have job : Computes src (Newton.Job.file ∘ j):=width.both (rounds.both (total.both (two_.both one_)))
  have inv:=job.then_ (Newton.Job.computed.reindex j)
  have pow_:=power_file src w _ _ positive width (minus row.first (const src 1)) inv
  have scale:=power_file src w _ _ positive width (header_ 1) two_
  exact Words.arithmetic src w _ _ .mul scale pow_

theorem indexed {α : Type} {src : α→Files.Word} (u : α→SideInput) (w:α→ℕ) (e:(x:α)→Fin (u x).m) (spin:α→Bool)
    (source_ : Computes src (fullSource ∘ u)) (idx : N src (fun x=>(e x).val))
    (flag : Computes src (fun x=>[spin x])) (width : N src w) (pos : ∀x,0<w x) :
    Words.Out src w (fun x=>(u x).weighed (w x) (e x) (spin x)) := by
  have incl:=Bank.incidence_file (raw ∘ u) e source_.first.second idx
  have start:=equals incl.second (const src 0)
  have weight:=one_weight u w (fun x=>(u x).side.owner (e x)) source_.second incl.first width pos
  have one_:=Words.nat_word src w (fun _=>1) (fun x=>Nat.one_lt_two_pow (pos x).ne') width (const src 1)
  have scale : Words.Out src w (fun x=>if (u x).flagged (e x) then (u x).vertexWeight (w x) ((u x).side.owner (e x)) else 1) := by
    apply (Loops.choose start weight one_).congr;intro x
    by_cases h:((u x).side.port (e x)).2.val=0 <;> simp [flagged,raw,h]
  have lo:=marginal u w e false source_.second idx width
  have hi:=marginal u w e true source_.second idx width
  have value:Words.Out src w (fun x=>(u x).unary (e x) (bit (spin x))) := by
    apply (Loops.choose flag hi lo).congr;intro x
    cases h:spin x <;> simp [h,bit]
  exact Words.arithmetic src w _ _ .mul value scale

theorem weight_at (u : SideInput) {E : Type} [Fintype E] [DecidableEq E] (p:E≃Fin u.m) (s w : ℕ) (v : Fin u.side.vertices)
    (ok : Valid u.b (u.tables p v)) :
    (u.vertexWeight w v : Element s w 1)=CreatedFactors.scalar (Element s w 1) (u.tables p v) u.b := by
  have odd:=ok.odd
  rw [sum_eq] at odd
  have n : Fintype.card (Ports (u.owner p) v)=u.side.arity v:=
    (Fintype.card_congr ((u.fiber p v).trans (u.side.coord v))).trans (Fintype.card_fin _)
  simp only [vertexWeight,CreatedFactors.scalar,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,sum_eq,n,reciprocal s w _ odd]

theorem vertex_at (u : SideInput) {E : Type} [Fintype E] [DecidableEq E] (p:E≃Fin u.m) (s w : ℕ)
    (v : Fin u.side.vertices) (x : Ports (u.owner p) v→Bool) (ok : Valid u.b (u.tables p v))
    (live : 0<Fintype.card (Ports (u.owner p) v)) :
    (∏i : Ports (u.owner p) v,(u.weighed w (p i.val) (x i) : Element s w 1))=((u.tables p v x).val:Element s w 1) := by
  let k:=(u.fiber p v).trans (u.side.coord v)
  have card : Fintype.card (Ports (u.owner p) v)=u.side.arity v:=(Fintype.card_congr k).trans (Fintype.card_fin _)
  let zero : Fin (u.side.arity v):= ⟨0,card ▸ live⟩
  let z:=u.vertexWeight w v
  have marks (i : Ports (u.owner p) v) : u.flagged (p i.val)=decide (k i=zero) := by
    rcases i with ⟨j,rfl⟩
    change decide ((u.side.port (p j)).2.val=0)=decide ((u.side.port (p j)).2=zero)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun e=>Fin.ext e,fun e=>congrArg Fin.val e⟩
  have value (i : Ports (u.owner p) v) : (u.weighed w (p i.val) (x i) : Element s w 1)=
      (CreatedFactors.unary (u.tables p v) u.b i (x i):Element s w 1)*(if k i=zero then (z:Element s w 1) else 1) := by
    have marg : u.unary (p i.val) (bit (x i))=CreatedFactors.unary (u.tables p v) u.b i (x i) := by
      rcases i with ⟨j,rfl⟩;exact (u.marginal_eq p j _).symm
    unfold weighed
    rw [Int.cast_mul,marg,marks]
    have own : u.side.owner (p i.val)=v:=i.property
    rw [own]
    by_cases flag:k i=zero <;> simp [flag,z]
  have once : (∏i,if k i=zero then (z:Element s w 1) else 1)=(z:Element s w 1) := by
    rw [←k.symm.prod_comp]
    simp
  rw [Finset.prod_congr rfl (fun i _=>value i),Finset.prod_mul_distrib,once,mul_comm,u.weight_at p s w v ok]
  exact (CreatedFactors.reassemble (DensePacketRing.OriginalNode.base s w) _ ok live x).symm

end Paper7.DenseCreation.SideInput
#print axioms Paper7.DenseCreation.SideInput.indexed
#print axioms Paper7.DenseCreation.SideInput.weight_at

#print axioms Paper7.DenseCreation.SideInput.vertex_at
