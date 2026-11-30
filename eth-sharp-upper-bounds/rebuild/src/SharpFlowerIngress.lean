import SharpFlowerWinner

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask choose)

structure Ingress (k : ℕ) where
  n : ℕ
  M : ℕ
  w : ℕ
  rows : List (Finset (Fin n))
  ready : rows.length<2^w
  pos : 0<M
  powerFits : M^k<2^w
  nodup : rows.Nodup
  reduced : ∀ {C D}, C ∈ rows → D ∈ rows → C ⊆ D → C=D

namespace Ingress
variable {k : ℕ}
def input (x : Ingress k) : Word :=
  pair (tally x.n) (pair (tally x.M) (pair (mask x.w 0) (records x.rows)))

def headMask (x : Ingress k) : Finset (Fin x.n) := x.rows.headD ∅

def padded (x : Ingress k) : Word := pair (bits x.headMask) (records x.rows.tail)

theorem anyEmpty_iff (x : Ingress k) : (∅ : Finset (Fin x.n)) ∈ x.rows ↔ x.rows=[∅] := by
  constructor
  · intro yes
    cases h : x.rows with
    | nil => simp [h] at yes
    | cons C rest =>
      have c : C ∈ x.rows := by simp [h]
      have e : (∅ : Finset (Fin x.n))=C := x.reduced yes c (Finset.empty_subset _)
      have D (A : Finset (Fin x.n)) (ha : A ∈ rest) : C=A :=
        e.symm.trans (x.reduced yes (by simp [h,ha]) (Finset.empty_subset _))
      cases rest with
      | nil => rw [←e]
      | cons A rest =>
        have impossible : C ∉ A::rest := by
          have uniq := x.nodup
          rw [h,List.nodup_cons] at uniq
          exact uniq.1
        exact (impossible (by simp [D A (by simp)])).elim
  · intro h
    simp [h]

def leaf (x : Ingress k) : Bool := x.rows.isEmpty || decide ((∅ : Finset (Fin x.n)) ∈ x.rows)

private theorem recordEmpty {n : ℕ} (rows : List (Finset (Fin n))) : records rows=[] ↔ rows=[] := by
  cases rows with
  | nil => simp [records]
  | cons C tail =>
    change Fields.unary (bits C).length ++ (bits C ++ records tail)=[] ↔ C::tail=[]
    simp [Fields.unary]

private theorem padded_printer (k : ℕ) : Prints (Ingress.input (k:=k)) Ingress.padded := by
  let src := Ingress.input (k:=k)
  have tail_ : Prints src (fun x => pair (tally x.M) (pair (mask x.w 0) (records x.rows))) := snd_ _ _
  have qs : Prints src (fun x=>records x.rows) := tail_.second.second
  have n : Prints src (fun x=>tally x.n) := fst_ _ _
  have blank := n.then_ (substitute (fun x : Ingress k=>tally x.n) (fun _=>[false]))
  have default_ : Prints src (fun x : Ingress k=>pair (bits (∅ : Finset (Fin x.n))) []) := by
    apply (blank.both (constant src [])).congr
    intro x
    congr 1
    simp [tally,bits,List.ofFn_eq_map,←List.map_eq_flatMap]
  apply (qs.ifEmpty default_ qs).congr
  intro x
  cases h : x.rows with
  | nil => simp [records,padded,headMask,h]
  | cons C rest =>
    simp only [List.length_eq_zero_iff,recordEmpty,List.cons_ne_nil,if_false]
    simp [padded,headMask,h,records]

/-- From the actual serialized rows, distinguish no rows from one empty
clause, including zero literal slots. The no-row test observes framing;
the empty-clause test observes actual mask bits, not its byte length. -/
theorem actual_terminal_tags (k : ℕ) :
    Prints (Ingress.input (k:=k)) (fun x =>
      [x.rows.isEmpty,decide ((∅ : Finset (Fin x.n)) ∈ x.rows)]) := by
  let src := Ingress.input (k:=k)
  have tail_ : Prints src (fun x => pair (tally x.M) (pair (mask x.w 0) (records x.rows))) := snd_ _ _
  have qs : Prints src (fun x=>records x.rows) := tail_.second.second
  have e : Prints src (fun x=>[x.rows.isEmpty]) := by
    apply (qs.ifEmpty (constant src [true]) (constant src [false])).congr
    intro x
    cases x.rows <;> simp [recordEmpty]
  have h := (padded_printer k).first.then_ (actual_card (fun x : Ingress k=>x.headMask))
  have z : Prints src (fun x=>[decide ((∅ : Finset (Fin x.n)) ∈ x.rows)]) := by
    apply (qs.ifEmpty (constant src [false])
      (h.ifEmpty (constant src [true]) (constant src [false]))).congr
    intro x
    cases h : x.rows with
    | nil => simp [recordEmpty]
    | cons C rest =>
      have E : C=∅ ↔ (∅ : Finset (Fin x.n)) ∈ x.rows := by
        constructor
        · intro same
          simp [h,same]
        · intro empty
          exact (x.reduced empty (by simp [h]) (Finset.empty_subset _)).symm
      simp only [List.length_eq_zero_iff,recordEmpty,h,List.cons_ne_nil,if_false,tally,List.length_replicate,headMask,
        List.headD_cons,Finset.card_eq_zero]
      by_cases yes : C=∅
      · simp [yes]
      · simp [yes,show (∅ : Finset (Fin x.n)) ∉ C::rest from h ▸ (fun a=>yes (E.mpr a))]
  exact e.append z

def scanInput (x : Ingress k) (h : ¬x.leaf = true) : ScanInput k := by
  have ready : 0<x.rows.length := by
    cases he : x.rows with
    | nil => exact (h (by simp [leaf,he])).elim
    | cons _ _ => simp
  exact ⟨x.n,x.M,x.w,x.rows,ready,x.ready,x.pos,x.powerFits⟩

end Ingress

#print axioms Ingress.anyEmpty_iff
#print axioms Ingress.actual_terminal_tags
end ETHSharpOuter.SparseDfs.Flower






