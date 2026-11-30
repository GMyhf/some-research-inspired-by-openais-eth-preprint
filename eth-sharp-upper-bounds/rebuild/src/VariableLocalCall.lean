import PowerWord
import MonomialScan

/-! Evaluate one grouped variable factor without enumerating variable
assignments. Its actual descriptor has one incidence mask per declared
variable, including empty masks for isolated variables. Against the
complement of the physical selected incidence mask, the real monomial
scanner counts exactly the untouched variables. -/
noncomputable section
namespace SharpETH.Compact.VariableLocalCall
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionCoordinateInput MainDifferences NativeDfsControl.Parts
open scoped Classical

def fibers {w n : ℕ} (v : Fin w → Fin n) : List (Finset (Fin w)) :=
  (List.finRange n).map (fun j => Finset.univ.filter (fun i => v i=j))

theorem fits_complement {w n : ℕ} (v : Fin w→Fin n) (S : Finset (Fin w)) (j : Fin n) :
    Finset.univ.filter (fun i => v i=j) ⊆ Sᶜ ↔ j∉S.image v := by
  constructor
  · intro h hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_compl.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩))) hi
  · intro h i hi
    apply Finset.mem_compl.mpr
    intro hs
    exact h (Finset.mem_image.mpr ⟨i,hs,(Finset.mem_filter.mp hi).2⟩)

theorem unused_count {w n : ℕ} (v : Fin w→Fin n) (S : Finset (Fin w)) :
    monomialCount (fibers v) Sᶜ = n-(S.image v).card := by
  unfold monomialCount fibers
  rw [List.filter_map,List.length_map]
  let l := (List.finRange n).filter (fun j => decide
    (Finset.univ.filter (fun i => v i=j) ⊆ Sᶜ))
  have h : l.toFinset = (S.image v)ᶜ := by
    ext j
    simp [l,fits_complement]
  change l.length = _
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),h,
    Finset.card_compl,Fintype.card_fin]

structure Input where
  w : ℕ
  n : ℕ
  v : Fin w→Fin n
  S : Finset (Fin w)
  p : ℕ
  ell : ℕ

def Input.key (a : Input) := List.ofFn (fun i : Fin a.w => decide (i∈a.S))
def Input.query (a : Input) := MonomialScan.query (fibers a.v) a.Sᶜ
def Input.source (a : Input) := pair (pair a.key a.query.bank) (pair (tally a.p) (tally a.ell))
def Input.out (a : Input) := words a.p a.ell (finiteReads a.p a.ell
  ((2:Jet a.p a.ell)^(a.n-(a.S.image a.v).card)))

theorem complemented : Prints Input.source (fun a=>a.query.file) := by
  let src := copy Input.source
  let old := src.first.first
  have neg := old.then_ (substitute Input.key (fun b => [!b]))
  have new : Prints Input.source (fun a => List.ofFn a.query.key) := by
    apply neg.congr
    intro a
    change a.key.flatMap (fun b=>[!b]) = _
    rw [←List.map_eq_flatMap]
    unfold Input.key
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    by_cases h : i∈a.S <;> simp [Input.query,MonomialScan.query,Function.comp_apply,h]
  exact new.both src.first.second

theorem counted : Prints Input.source (fun a=>tally (a.n-(a.S.image a.v).card)) := by
  have z := complemented.then_ (MonomialScan.lookup.reindex Input.query)
  apply z.congr
  intro a
  change MonomialScan.answer (MonomialScan.query (fibers a.v) a.Sᶜ) = _
  rw [MonomialScan.exact_count,unused_count]

theorem printed : Prints Input.source Input.out := by
  let src := copy Input.source
  have out := PowerWord.produced Input.source Input.p Input.ell
    (fun a=>a.n-(a.S.image a.v).card) src.second.first src.second.second counted
  apply out.congr
  intro a
  unfold PowerWord.answer Input.out
  have equal (u : ℕ) : TinySign.scalar a.p a.ell ((2:Coeff a.p)^u) = (2:Jet a.p a.ell)^u := by
    unfold TinySign.scalar
    rw [map_pow, map_ofNat, map_pow, map_ofNat]
  rw [equal]

theorem executed :
    ∃D : Decider,∃o : Fin D.k,∃C e : ℕ,∀a : Input,∃t ≤ C*(a.source.length+1)^e,
      FileCall.Returns D o (Fields.word a.source) (Fields.word a.out) t t :=
  printed.returns

#print axioms fits_complement
#print axioms unused_count
#print axioms complemented
#print axioms counted
#print axioms printed
#print axioms executed
end SharpETH.Compact.VariableLocalCall