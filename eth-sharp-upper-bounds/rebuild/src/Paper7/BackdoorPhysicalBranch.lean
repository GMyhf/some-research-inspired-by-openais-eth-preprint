import Paper7.BackdoorPhysicalChoice

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
open Finset Logic
def allowedAt (L:Input n r) (A B:Support n) (d:Fin 3):Bool:=
  match firstOpen L B with
  | none=>true
  | some t=>decide (t.at_ d∈A)
def nextSet (L:Input n r) (A B:Support n) (d:Fin 3):Support n:=
  match firstOpen L B with
  | none=>B
  | some t=>if t.at_ d∈A then insert (t.at_ d) B else B

theorem permit_iff (L:Input n r) (A B:Support n) (d:Fin 3):
    allowedAt L A B d=true ↔ ¬(firstOpen L B).isSome=true ∨ ∃t,firstOpen L B=some t ∧ t.at_ d∈A:=by
  cases h:firstOpen L B <;>simp [allowedAt,h]

theorem inserted_iff (L:Input n r) (A B:Support n) (d:Fin 3) (i:Fin n):
    i∈nextSet L A B d ↔ i∈B ∨ ∃t,(firstOpen L B=some t ∧ t.at_ d∈A) ∧ t.at_ d=i:=by
  cases hit:firstOpen L B with
  | none=>simp [nextSet,hit]
  | some t=>
    by_cases ok:t.at_ d∈A
    · simp only [nextSet,hit,if_pos ok,mem_insert,Option.some.injEq]
      constructor
      · rintro (rfl|owned)
        · exact Or.inr ⟨t,⟨rfl,ok⟩,rfl⟩
        · exact Or.inl owned
      · rintro (owned|⟨u,⟨eq,_⟩,picked⟩)
        · exact Or.inr owned
        · exact Or.inl (eq ▸ picked.symm)
    · simp only [nextSet,hit,if_neg ok,Option.some.injEq]
      constructor
      · exact Or.inl
      · rintro (h|⟨u,⟨rfl,wrong⟩,_⟩);exact h;exact False.elim (ok wrong)

abbrev State (n:ℕ):=Bool×Support n
def state (s:State n):Option (Support n):=if s.1 then some s.2 else none
def step (L:Input n r) (A:Support n) (d:Fin 3) (s:State n):State n:=(s.1 && allowedAt L A s.2 d,nextSet L A s.2 d)
theorem step_state (L:Input n r) (A:Support n) (d:Fin 3) (s:State n):state (step L A d s)=hop L A d (state s):=by
  rcases s with ⟨live,B⟩
  cases live with
  | false=>rfl
  | true=>cases hit:firstOpen L B with
    | none=>simp [state,step,allowedAt,nextSet,hop,hit]
    | some t=>by_cases yes:t.at_ d∈A <;>simp [state,step,allowedAt,nextSet,hop,hit,yes]

def endFlag (L:Input n r) (s:State n):Bool:=s.1 && !(firstOpen L s.2).isSome
theorem last_state (L:Input n r) (s:State n):state (endFlag L s,s.2)=output L (state s):=by
  rcases s with ⟨live,B⟩;cases live with
  | false=>rfl
  | true=>cases hit:firstOpen L B <;>simp [state,output,endFlag,hit]

def steps (L:Input n r) (A:Support n) (ds:List (Fin 3)) (s:State n):State n:=ds.foldl (fun v d=>step L A d v) s
theorem route_state (L:Input n r) (A:Support n) (ds:List (Fin 3)) (s:State n):state (steps L A ds s)=route L A (state s) ds:=by
  induction ds generalizing s with
  | nil=>rfl
  | cons d ds ih=>change state (steps L A ds (step L A d s))=route L A (hop L A d (state s)) ds;rw [ih,step_state]

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.route_state
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Scan.inserted_iff
