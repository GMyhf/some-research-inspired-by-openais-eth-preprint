import NativeFrozenScalar
import NativeRawDispatcher

/-! Row-local witnesses for the literal scheduling transport. The
inputs are exact lists of original occurrence ports, not contraction
equalities. This separates endpoint enumeration from numerical rows. -/
noncomputable section
namespace Paper7.DiagonalCompose.OrderedSemantics
open DefinitionalCNF CNFCloning SourceFormula CNFPortNetwork
open OrdinaryMenuProbe.SlotSpins
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable

theorem spin_ofFn {m : Nat} (z : Fin m→Bool) (i : Fin m) :
    spin (List.ofFn z) i.val=z i := by
  have hi : i.val < (List.ofFn z).length := by simpa only [List.length_ofFn] using i.isLt
  unfold spin
  rw [List.getElem?_eq_getElem hi]
  simp

/-- Ordered source incidence on an equality row requires only an exact
enumeration, not invariance under a guessed change of clone order. -/
theorem equality_by_ports {V : Type} [Fintype V] (G : CNF V) (v : V) (m : Nat)
    (e : Fin m ≃ {i : Position G // owner G i=v}) (x : {i : Position G // owner G i=v}→Bool) :
    let bits := List.ofFn (fun i=>x (e i))
    WireCopies.table (owner G) (fun _ _=>(1:Int)) v x =
      if bits.isEmpty then 2 else if Dispatch.variableOK bits then 1 else 0 := by
  let bits := List.ofFn (fun i=>x (e i))
  have len : bits.length=m := by simp [bits]
  have all_ (b : Bool) : (∀i,x i=b) ↔
      (∀q : Fin bits.length,spin bits q.val=b) := by
    constructor
    · intro known q
      let k : Fin m := ⟨q.val,len ▸ q.isLt⟩
      exact (spin_ofFn (fun i=>x (e i)) k).trans (known (e k))
    · intro known y
      let k := e.symm y
      let q : Fin bits.length := ⟨k.val,len.symm ▸ k.isLt⟩
      have H := known q
      rw [show spin bits q.val=x (e k) from spin_ofFn (fun i=>x (e i)) k,Equiv.apply_symm_apply] at H
      exact H
  change WireCopies.table (owner G) (fun _ _=>(1:Int)) v x =
      if bits.isEmpty then 2 else if Dispatch.variableOK bits then 1 else 0
  unfold WireCopies.table Dispatch.variableOK
  simp only [Fintype.sum_bool,all_]
  by_cases H : bits.isEmpty
  · have zero : bits.length=0 := by simpa using H
    have all (b : Bool) (i : Fin bits.length) : spin bits i.val=b := by
      have := i.isLt; omega
    rw [if_pos H, if_pos (all true), if_pos (all false)]
    decide
  · have ne : bits ≠ [] := fun h => H (by rw [h]; rfl)
    have P : 0 < bits.length := List.length_pos_iff.mpr ne
    have clash : ¬((∀q : Fin bits.length,spin bits q.val=false) ∧
      (∀q : Fin bits.length,spin bits q.val=true)) := by
      intro hh
      exact Bool.false_ne_true ((hh.1 ⟨0,P⟩).symm.trans (hh.2 ⟨0,P⟩))
    rw [if_neg H]
    simp only [decide_eq_true_eq]
    by_cases a : ∀q : Fin bits.length, spin bits q.val=false
    · have b : ¬(∀q : Fin bits.length, spin bits q.val=true) := fun b=>clash ⟨a,b⟩
      rw [if_pos a, if_neg b, if_pos (Or.inl a)]
      all_goals decide
    · by_cases b : ∀q : Fin bits.length, spin bits q.val=true
      · rw [if_neg a, if_pos b, if_pos (Or.inr b)]
        all_goals decide
      · have h : ¬((∀q : Fin bits.length, spin bits q.val=false) ∨
            (∀q : Fin bits.length, spin bits q.val=true)) := fun h=>h.elim a b
        rw [if_neg a, if_neg b, if_neg h]
        all_goals decide


theorem clause_by_ports {V : Type} [Fintype V] (G : CNF V) (c : Fin G.length)
    (x : {i : Position G // clauseEnd G i=c}→Bool) :
    let bits := List.ofFn (fun i : Fin G[c].length=>x ⟨⟨c,i⟩,rfl⟩)
    let signs := G[c].map Prod.snd
    clauseTable (R:=Int) G c x = if Dispatch.clauseOK bits signs then 1 else 0 := by
  let z : Fin G[c].length→Bool := fun i=>x ⟨⟨c,i⟩,rfl⟩
  let bits := List.ofFn z
  let signs := G[c].map Prod.snd
  have len : bits.length=G[c].length := List.length_ofFn
  have read (i : Fin G[c].length) : spin signs i.val=G[c][i.val].2 := by
    simp [spin,signs]
  have exactTest (b s : Bool) : (if s then b else !b)=true ↔ b=s := by
    cases b <;> cases s <;> decide
  have hit : (List.ofFn (fun j : Fin G[c].length=>if G[c][j].2 then z j else !(z j))).any id=true ↔
      ∃q : Fin bits.length,spin bits q.val=spin signs q.val := by
    simp only [List.any_eq_true,List.mem_ofFn,id_eq]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,good⟩
      exact ⟨⟨i.val,len.symm ▸ i.isLt⟩,
        (spin_ofFn z i).trans (((exactTest ..).mp good).trans (read i).symm)⟩
    · rintro ⟨i,good⟩
      let j : Fin G[c].length := ⟨i.val,len ▸ i.isLt⟩
      refine ⟨_,⟨j,rfl⟩,(exactTest ..).mpr ?_⟩
      exact (spin_ofFn z j).symm.trans (good.trans (read j))
  unfold clauseTable Dispatch.clauseOK
  change (if _ then (1:Int) else 0) = (if decide (∃q : Fin bits.length,spin bits q.val=spin signs q.val) then 1 else 0)
  let A := (List.ofFn (fun j : Fin G[c].length=>if G[c][j].2 then z j else !(z j))).any id = true
  let B := ∃q : Fin bits.length,spin bits q.val=spin signs q.val
  change (if A then (1:Int) else 0) = (if decide B = true then 1 else 0)
  by_cases h : B
  · rw [if_pos (hit.mpr h), if_pos (decide_eq_true h)]
  · rw [if_neg (fun p=>h (hit.mp p)), if_neg (fun p=>h (of_decide_eq_true p))]

#print axioms equality_by_ports
#print axioms clause_by_ports
end Paper7.DiagonalCompose.OrderedSemantics

namespace Paper7.DiagonalCompose.OrderedSemantics
open DefinitionalCNF CNFCloning SourceFormula CNFPortNetwork
open NativeDfsActive.Direct NativeDfsActive
open OrdinaryMenuProbe.SlotSpins PermissionUniversalPath
open scoped Classical
attribute [local instance] Classical.propDecidable

/-- All coverage-side obligations are geometric: exact owner maps and
literal lists on the frozen vertex numbering. No whole contraction,
coefficient value, or computational callback is assumed. -/
structure CanonicalLists {V : Type} [Fintype V]
    (G : CNF V) (g : OriginalGraph) where
  wire : Fin g.E ≃ Position G × Bool
  left : Fin g.V ≃ Nodes G
  right : Fin g.H ≃ Unit ⊕ Position G
  ownerL : ∀e, sideOwner G (wire e)=left (g.x e)
  ownerR : ∀e, (Sum.inr (wire e).1 : Unit ⊕ Position G)=right (g.y e)
  var_size : V→Nat
  var_ports : (v : V)→Fin (var_size v) ≃ {i : Position G // owner G i=v}
  var_bits : ∀ (s : Fin g.E→Bool) (v : V),
    orderedPorts g.x (left.symm (.inl v)) s =
      List.ofFn (fun i=>s (wire.symm (((var_ports v) i).val,false)))
  clause_bits : ∀ (s : Fin g.E→Bool) (c : Fin G.length),
    orderedPorts g.x (left.symm (.inr c)) s =
      List.ofFn (fun i : Fin G[c].length=>s (wire.symm (⟨c,i⟩,true)))
  matrix_bits : ∀ (s : Fin g.E→Bool) (e : Position G),
    orderedPorts g.y (right.symm (.inr e)) s =
      [s (wire.symm (e,false)),s (wire.symm (e,true))]
  isolated_bits : ∀ (s : Fin g.E→Bool),
    orderedPorts g.y (right.symm (.inl ())) s=[]

def entry {V : Type} [Fintype V] {G : CNF V} {g : OriginalGraph}
    (cert : CanonicalLists G g) (j : Nat) (full : Bool)
    (i : Fin (g.V+g.H)) (bits : List Bool) (_ : Nat) : FinitePrecision.Word g.p :=
  Fin.addCases
    (fun v=>match cert.left v with
      | .inl _=>if bits.isEmpty then 2 else if Dispatch.variableOK bits then 1 else 0
      | .inr c=>if Dispatch.clauseOK bits (G[c].map Prod.snd) then 1 else 0)
    (fun v=>match cert.right v with
      | .inl _=>((padScale G j g.p full : Int) : FinitePrecision.Word g.p)
      | .inr _=>(((mat^(j+1)) (spin bits 0) (spin bits 1) : Int) : FinitePrecision.Word g.p)) i

def problem {V : Type} [Fintype V] {G : CNF V} {g : OriginalGraph}
    (cert : CanonicalLists G g) (j : Nat) (full : Bool) : Problem := ⟨g,entry cert j full⟩

def canonical_rows {V : Type} [Fintype V] {G : CNF V} {g : OriginalGraph}
    (cert : CanonicalLists G g) (j : Nat) (full : Bool) :
    OrderedRows (problem cert j full) (compactWordNet G j g.p full) := by
  refine ⟨cert.wire,cert.left,cert.right,cert.ownerL,cert.ownerR,?_,?_⟩
  · intro s i
    let assign := fun e : Position G×Bool=>s (cert.wire.symm e)
    obtain ⟨v,rfl⟩ := cert.left.symm.surjective i
    cases v with
    | inl v =>
      change entry cert j full _ (orderedPorts g.x (cert.left.symm (.inl v)) s) 0=
        (compactWordNet G j g.p full).lval _ assign
      rw [cert.var_bits]
      have hp := equality_by_ports G v (cert.var_size v) (cert.var_ports v)
        (fun e=>assign (e.val,false))
      simp only [problem,entry,Fin.addCases_left,Equiv.apply_symm_apply,compactWordNet,
        SourceSeats.mapNet,weightedNetwork,NativeNetwork.ofTables,physicalTable]
      rw [hp]
      dsimp only [assign]
      split <;> simp
    | inr c =>
      change entry cert j full _ (orderedPorts g.x (cert.left.symm (.inr c)) s) 0=
        (compactWordNet G j g.p full).lval _ assign
      rw [cert.clause_bits]
      have hp := clause_by_ports G c (fun e=>assign (e.val,true))
      simp only [problem,entry,Fin.addCases_left,Equiv.apply_symm_apply,compactWordNet,
        SourceSeats.mapNet,weightedNetwork,NativeNetwork.ofTables,physicalTable]
      rw [hp]
      dsimp only [assign]
      split <;> simp
  · intro s i
    obtain ⟨v,rfl⟩ := cert.right.symm.surjective i
    cases v with
    | inl w =>
      cases w
      simp [problem,entry,compactWordNet,SourceSeats.mapNet,weightedNetwork,NativeNetwork.ofTables]
    | inr e =>
      change entry cert j full _ (orderedPorts g.y (cert.right.symm (.inr e)) s) 0=_
      rw [cert.matrix_bits]
      simp [problem,entry,compactWordNet,SourceSeats.mapNet,weightedNetwork,NativeNetwork.ofTables,spin]

#print axioms canonical_rows
end Paper7.DiagonalCompose.OrderedSemantics
