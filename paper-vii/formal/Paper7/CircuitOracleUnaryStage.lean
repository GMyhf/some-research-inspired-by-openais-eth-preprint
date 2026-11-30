import Paper7.CircuitOracleProbeClock

/-! A fully effective unary challenge: if the zero-row run accepts,
leave it zero; otherwise put a one at the first genuinely unprobed
key. The machine's complete same-oracle answer is unchanged. -/

namespace Paper7.CircuitLanguages.Relativized.UnaryStage
open Hidden Probes

def unary (n : ℕ) : ReductionLanguages.Input := ⟨n,fun _ => true⟩
def row (k n : ℕ) : Word := Fields.natField k++List.replicate n true
def site (v : Word) (m : ℕ) (i : Fin (2^m)) : Raw := (v,Stage.Coding.bits m i)

theorem site_inj (v : Word) (m : ℕ) : Function.Injective (site v m) := by
  intro i j eq
  have bits := congrArg Prod.snd eq
  exact Option.some.inj ((Stage.Coding.key_bits i).symm.trans ((congrArg (Stage.Coding.key m) bits).trans (Stage.Coding.key_bits j)))

def fresh (v : Word) (m : ℕ) (log : List Raw) : Fin (2^m) :=
  ((List.finRange (2^m)).find? (fun i => decide (site v m i∉log))).getD ⟨0,Nat.two_pow_pos _⟩

theorem fresh_absent (v : Word) (m : ℕ) (log : List Raw) (small : log.length<2^m) :
    site v m (fresh v m log)∉log := by
  unfold fresh
  cases eq : (List.finRange (2^m)).find? (fun i => decide (site v m i∉log)) with
  | some i => exact of_decide_eq_true (List.find?_some (p:=fun j => decide (site v m j∉log)) eq)
  | none =>
    have all (i : Fin (2^m)) : site v m i∈log := by
      simpa using List.find?_eq_none.mp eq i (List.mem_finRange i)
    let f (i : Fin (2^m)) : ↥log.toFinset := ⟨site v m i,List.mem_toFinset.mpr (all i)⟩
    have inject : Function.Injective f := fun _ _ h => site_inj v m (congrArg Subtype.val h)
    have size := Fintype.card_le_of_injective f inject
    simp only [Fintype.card_fin,Fintype.card_coe] at size
    exact False.elim ((small.not_ge (size.trans (List.toFinset_card_le _))))

def probe (base : Raw→Bool) (v : Word) (m : ℕ) (work : Tree Raw Bool) :=
  site v m (fresh v m (trace base work))

def patch (base : Raw→Bool) (v : Word) (m : ℕ) (work : Tree Raw Bool) (a : Raw) : Bool :=
  if Tree.value base work then base a else if a=probe base v m work then true else base a

theorem unchanged (base : Raw→Bool) (v : Word) (m : ℕ) (work : Tree Raw Bool) (fee : (trace base work).length<2^m) :
    Tree.value (patch base v m work) work=Tree.value base work := by
  symm
  apply trace_same
  intro a hit
  have diff : a≠probe base v m work := by
    intro eq
    rw [eq] at hit
    exact fresh_absent v m _ fee hit
  simp [patch,diff]

def nonempty (r : Raw→Bool) (v : Word) (m : ℕ) := (List.finRange (2^m)).any (fun i => r (site v m i))

theorem opposite (base : Raw→Bool) (v : Word) (m : ℕ) (work : Tree Raw Bool)
    (zero : ∀i,base (site v m i)=false) :
    nonempty (patch base v m work) v m= !Tree.value base work := by
  cases ans : Tree.value base work with
  | true => simp [nonempty,patch,ans,zero]
  | false =>
    simp only [Bool.not_false,nonempty,List.any_eq_true,List.mem_finRange,true_and]
    exact ⟨fresh v m (trace base work),by simp [patch,ans,probe]⟩

theorem size (v : Word) (m : ℕ) (i : Fin (2^m)) : (raw (site v m i).1 (site v m i).2).length=2*v.length+2+m := by
  simp [site,raw_size,Stage.Coding.bits_length]

theorem before (base : Raw→Bool) (v : Word) (m : ℕ) (work : Tree Raw Bool) (a : Raw)
    (short : (raw a.1 a.2).length<2*v.length+2+m) : patch base v m work a=base a := by
  have diff : a≠probe base v m work := by
    intro eq
    rw [eq,probe,size] at short
    omega
  simp [patch,diff]

theorem supported (base : Raw→Bool) (v : Word) (m : ℕ) (work : Tree Raw Bool) (T : ℕ)
    (old : ∀a : Raw,T<(raw a.1 a.2).length → base a=false) (fit : 2*v.length+2+m≤T) :
    ∀a : Raw,T<(raw a.1 a.2).length → patch base v m work a=false := by
  intro a long
  have diff : a≠probe base v m work := by
    intro eq
    rw [eq,probe,size] at long
    omega
  simp [patch,diff,old a long]

theorem error (a : Exponent) (M : Machine q k) (n k₀ m : ℕ) (base : Raw→Bool)
    (positive : 1≤m) (large : 16≤(m:ℝ)^a.alpha)
    (zero : ∀i,base (site (row k₀ n) m i)=false) (fit : 2*(row k₀ n).length+2+m≤a.stageTime m) :
    let P := CircuitScheme.scheme a.ticks
    let work := execution P M (unary n) (a.stageTime m)
    let current := patch base (row k₀ n) m work
    ∀later : Raw→Bool,(∀v : Raw,(raw v.1 v.2).length≤a.stageTime m → current v=later v) →
      M.readout (M.execute (P.oracle later) 0 (M.initial (unary n)) (a.stageTime m))≠nonempty later (row k₀ n) m := by
  dsimp only
  let v := row k₀ n
  let P := CircuitScheme.scheme a.ticks
  let t := a.stageTime m
  let work := execution P M (unary n) t
  let current := patch base v m work
  intro later agree
  change M.readout (M.execute (P.oracle later) 0 (M.initial (unary n)) t)≠nonempty later v m
  have freeze : Tree.value current work=Tree.value later work :=
    TreeSub.congr _ _ (execution_support P M (unary n) t) _ _ agree
  have rowEq : nonempty later v m=nonempty current v m := by
    unfold nonempty
    congr 1
    funext i
    exact (agree _ (by rw [size]; exact fit)).symm
  rw [←execution_value P M (unary n) t later,←freeze,rowEq,unchanged _ _ _ _ (a.few M _ base m positive large),
    opposite _ _ _ _ zero]
  cases Tree.value base work <;> decide

end Paper7.CircuitLanguages.Relativized.UnaryStage
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.error
