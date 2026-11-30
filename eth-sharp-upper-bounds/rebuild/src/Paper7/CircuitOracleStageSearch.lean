import Paper7.CircuitOracleChallenge

/-! Exhaustively find the first finite table with an actual erroneous
row. All branches of the finite search are effective; the arbitrary
advice used in the counting proof does not enter the search program. -/

namespace Paper7.CircuitLanguages.Relativized.Stage
open Hidden

def vectors (v : List X) : (N : ℕ)→List (Fin N→X)
  | 0 => [Fin.elim0]
  | n+1 => v.flatMap (fun x => (vectors v n).map (fun xs => Fin.cons x xs))

theorem vectors_full (v : List X) (all : ∀x,x∈v) (n : ℕ) (x : Fin n→X) : x∈vectors v n := by
  induction n with
  | zero =>
    have eq : x=Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [vectors,eq]
  | succ n ih =>
    rw [vectors,List.mem_flatMap]
    refine ⟨x 0,all _,List.mem_map.mpr ⟨fun i => x i.succ,ih _,?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def worlds (N w : ℕ) : List (World N (2^w)) :=
  (vectors [false,true] N).flatMap (fun b => (vectors (List.finRange (2^w)) N).map (fun z => (b,z)))

theorem worlds_full (u : World N (2^w)) : u∈worlds N w := by
  refine List.mem_flatMap.mpr ⟨u.1,vectors_full _ (fun b => by cases b <;> decide) _ _,
    List.mem_map.mpr ⟨u.2,vectors_full _ List.mem_finRange _ _,rfl⟩⟩

def mismatch (P : Scheme) (M : Machine q k) (base : Raw→Bool) (n w T : ℕ)
    (u : World (2^n) (2^w)) := (List.finRange (2^n)).any (fun i =>
      answerAt P M (install base n w u) n T i != rowValue P (install base n w u) n w i)

def chooseWorld (P : Scheme) (M : Machine q k) (base : Raw→Bool) (n w T : ℕ) : World (2^n) (2^w) :=
  ((worlds (2^n) w).find? (mismatch P M base n w T)).getD
    (fun _ => false,fun _ => ⟨0,Nat.two_pow_pos _⟩)

structure Bounds (P : Scheme) (n w D T : ℕ) : Prop where
  wide : 128≤w
  rows : 16*w≤2^n
  advice : 128*Coding.count D≤2^n
  pos : 1≤T
  probes : T≤2^(w/4+1)
  short : ∀z,P.pad z≤T → z.length≤D
  fit : 2*n+2+w≤T

theorem choose_exact (P : Scheme) (M : Machine q k) (base : Raw→Bool) (n w D T : ℕ)
    (h : Bounds P n w D T) :
    ∃i:Fin (2^n),∀later : Raw→Bool,
      (∀v : Raw,(raw v.1 v.2).length≤T → install base n w (chooseWorld P M base n w T) v=later v) →
      answerAt P M later n T i≠rowValue P later n w i := by
  obtain ⟨u,i,stable⟩ := defeat P M base n w D T h.wide h.rows h.advice h.pos h.probes h.short h.fit
  have wrong := stable (install base n w u) (fun _ _ => rfl)
  have ok : mismatch P M base n w T u=true := by
    exact List.any_eq_true.mpr ⟨i,List.mem_finRange i,bne_iff_ne.mpr wrong⟩
  have found : mismatch P M base n w T (chooseWorld P M base n w T)=true := by
    unfold chooseWorld
    cases s : (worlds (2^n) w).find? (mismatch P M base n w T) with
    | none => exact False.elim ((List.find?_eq_none.mp s _ (worlds_full u)) ok)
    | some v => exact List.find?_some s
  obtain ⟨j,_,bad⟩ := List.any_eq_true.mp found
  refine ⟨j,fun later agree => ?_⟩
  rw [←stable_answer P M _ later n T agree j,←stable_row P _ later n w T j h.fit agree]
  exact bne_iff_ne.mp bad

end Paper7.CircuitLanguages.Relativized.Stage
#print axioms Paper7.CircuitLanguages.Relativized.Stage.choose_exact
