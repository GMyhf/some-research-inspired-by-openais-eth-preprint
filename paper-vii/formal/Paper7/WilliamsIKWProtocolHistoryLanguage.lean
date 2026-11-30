import Paper7.WilliamsIKWProtocolHistoryFile

/-! The public bit language uses exactly the universal machine's fixed
exponential guess length. Arbitrary guesses split into one complete history
and an ignored suffix. Conversely every complete history extends to a guess
of exactly that required length. -/
noncomputable section
namespace Paper7.WilliamsIKW.HistoryFile
open WilliamsHierarchy WilliamsTableau WilliamsCertificate WilliamsLex NativeDfsControl NativeDfsControl.Files
open CircuitLanguages ReductionLanguages
variable {p : WilliamsHierarchy.Program}

theorem split_table {a b : ℕ} (le : a ≤ b) (g : Fin b → Bool) :
    ∃u : Fin a → Bool, ∃extra : Files.Word, List.ofFn g = List.ofFn u ++ extra := by
  let u := fun i : Fin a => g (Fin.castLE le i)
  have same : List.ofFn u = (List.ofFn g).take a := by
    apply List.ext_getElem
    · simp [le]
    · intro i hi hj; rw [List.getElem_ofFn, List.getElem_take, List.getElem_ofFn]; rfl
  exact ⟨u, (List.ofFn g).drop a, by rw [same, List.take_append_drop]⟩

theorem extend_table {a b : ℕ} (le : a ≤ b) (u : Fin a → Bool) :
    ∃extra : Files.Word, ∃g : Fin b → Bool, List.ofFn g = List.ofFn u ++ extra := by
  let extra := List.replicate (b-a) false
  let w := List.ofFn u ++ extra
  have size : w.length = b := by simp only [w, extra, List.length_append, List.length_ofFn, List.length_replicate]; omega
  exact ⟨extra, fun i => w.get (i.cast size.symm), by
    apply List.ext_getElem (by rw [List.length_ofFn, ←size]); intro i hi hj; rw [List.getElem_ofFn]; rfl⟩

def input (I : Instance) (y : Fin (WilliamsLex.span p I) → Bool) : Files.Word := Request.head I ++ List.ofFn y
def acceptedBit (I : Instance) (y : Fin (WilliamsLex.span p I) → Bool) : Prop :=
  ∃w : Wire p I.h I.d, Valid (Fields.word I.x) (decodeTable I.time_room w) ∧ w y=true

theorem address_language (p : WilliamsHierarchy.Program) : ∃L : Language, NE L ∧
    ∀(I : Instance) (y : Fin (WilliamsLex.span p I) → Bool), L (Fields.word (input I y)) ↔ acceptedBit I y := by
  obtain ⟨V, law⟩ := Request.judged p
  refine ⟨Universal.U V, Universal.universal_ne V, ?_⟩
  intro I y
  let w := input I y
  let B := 2^(w.length+1)
  have room : capacity p I ≤ B := by
    apply Nat.pow_le_pow_right Nat.zero_lt_two
    change WilliamsLex.span p I ≤ (Request.head I ++ List.ofFn y).length+1
    simp only [List.length_append, List.length_ofFn]; omega
  have rel (u : Fin (capacity p I) → Bool) (extra : Files.Word) :
      Accepts V.decider (Fields.word (disk w (List.ofFn u ++ extra))) ↔
      let q : Request p := ⟨I, y, u, extra⟩
      q.old.valid ∧ q.lookup.value=true := by
    let q : Request p := ⟨I,y,u,extra⟩
    have e : q.queryWord = w := q.fixed_header
    simpa only [Request.disk_, e, Request.rest, q, Request.value] using law q
  change (∃g : Fin B → Bool, Accepts V.decider (Fields.word (disk (Fields.bits (Fields.word w)) (List.ofFn g)))) ↔ _
  rw [Fields.bits_word]
  constructor
  · rintro ⟨g, ok⟩
    obtain ⟨u, extra, eq_⟩ := split_table room g
    rw [eq_] at ok
    let q : Request p := ⟨I,y,u,extra⟩
    have got := (rel u extra).mp ok
    exact ⟨q.old.wire, got.1, got.2⟩
  · rintro ⟨hist, ok, bit⟩
    let u := fun i : Fin (capacity p I) => hist (FiniteThreshold.digits _ i.val)
    have same : ∀extra : Files.Word, (Request.mk I y u extra).old.wire=hist := by
      intro extra; funext addr
      change hist (FiniteThreshold.digits _ (FiniteThreshold.number addr))=hist addr
      apply congrArg hist
      exact FiniteThreshold.number_injective _ (FiniteThreshold.number_digits _ _ (FiniteThreshold.number_lt _))
    obtain ⟨extra,g,eq_⟩ := extend_table room u
    refine ⟨g, ?_⟩
    rw [eq_]
    apply (rel u extra).mpr
    let q : Request p := ⟨I,y,u,extra⟩
    change Valid _ (decodeTable I.time_room q.old.wire) ∧ q.old.wire y=true
    rw [show q.old.wire=hist from same extra]
    exact ⟨ok,bit⟩
end Paper7.WilliamsIKW.HistoryFile
#print axioms Paper7.WilliamsIKW.HistoryFile.address_language
