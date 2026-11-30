import Paper7.WordMultiTapeComposition

/-! A finite local multitape table with a read-only one-way fair-bit
stream. Deterministic instructions leave its cursor fixed. A read
instruction consumes exactly one previously unread bit. -/
namespace Paper7.QuantumFairPhysical
open WordSimulation.MultiTape
structure Operation (Q:Type) (k B:ℕ) where
  control:Q
  paint:Fin k→Fin B→Bool
  move:Fin k→Fin 3
inductive Command (Q:Type) (k B:ℕ) where
  | stop
  | deterministic (action:Operation Q k B)
  | request (zero one:Operation Q k B)
structure Machine (Q:Type) (k B:ℕ) where
  transition:Q→(Fin k→Fin B→Bool)→Command Q k B
structure State (Q:Type) (k B:ℕ) where
  control:Q
  head:Fin k→ℤ
  tape:Fin k→ℤ→Fin B→Bool
  coinHead:ℕ
def State.observe (c:State Q k B) (i:Fin k):=c.tape i (c.head i)
def exec (z:Operation Q k B) (c:State Q k B) (used:ℕ):State Q k B:=
  ⟨z.control,fun i=>c.head i+displacement (z.move i),fun i j b=>if j=c.head i then z.paint i b else c.tape i j b,used⟩
def tick (M:Machine Q k B) (input:ℕ→Bool) (c:State Q k B):State Q k B:=
  match M.transition c.control c.observe with
  | .stop=>c
  | .deterministic op=>exec op c c.coinHead
  | .request zero one=>exec (if input c.coinHead then one else zero) c (c.coinHead+1)
def trace (M:Machine Q k B) (input:ℕ→Bool) (c:State Q k B):ℕ→State Q k B
  | 0=>c
  | n+1=>tick M input (trace M input c n)
theorem split (M:Machine Q k B) (bits:ℕ→Bool) (c:State Q k B) (s t:ℕ):
    trace M bits c (s+t)=trace M bits (trace M bits c s) t:=by
  induction t with | zero=>rfl | succ t ih=>rw [Nat.add_succ,trace,ih];rfl
def embed (H:Type) (c:Config q k B) (h:ℕ):State ((Fin q→Bool)⊕H) k B:=⟨.inl c.register,c.head,c.tape,h⟩
def taken (H:Type) (a:Action q k B):Operation ((Fin q→Bool)⊕H) k B:=⟨.inl a.register,a.write,a.move⟩
def extended (M:WordSimulation.MultiTape.Machine q k B)
    (exit:(Fin q→Bool)→(Fin k→Fin B→Bool)→Command ((Fin q→Bool)⊕H) k B)
    (handler:H→(Fin k→Fin B→Bool)→Command ((Fin q→Bool)⊕H) k B):Machine ((Fin q→Bool)⊕H) k B where
  transition
    | .inr state,obs=>handler state obs
    | .inl r,obs=>match M.table[code (Sum.elim r (fun i:Fin k×Fin B=>obs i.1 i.2))] with
      | none=>exit r obs
      | some a=>.deterministic (taken H a)
theorem single (M:WordSimulation.MultiTape.Machine q k B) (exit handler) (c:Config q k B) (a:Action q k B)
    (actual:M.table[code (read c)]=some a) (h:ℕ) (bits:ℕ→Bool):
    tick (extended (H:=H) M exit handler) bits (embed H c h)=embed H (step M c) h:=by
  have run_:(extended (H:=H) M exit handler).transition (embed H c h).control (embed H c h).observe=.deterministic (taken H a):=by
    change (match M.table[code (read c)] with
      | none=>exit c.register _
      | some op=>Command.deterministic (taken H op))=_
    rw [actual]
  rw [tick,run_];simp only [step,result,actual,Option.getD_some];rfl
theorem follows (M:WordSimulation.MultiTape.Machine q k B) (exit handler) (c:Config q k B) (t:ℕ) (h:ℕ) (bits:ℕ→Bool)
    (live:∀j<t,M.table[code (read (run M c j))]≠none):
    trace (extended (H:=H) M exit handler) bits (embed H c h) t=embed H (run M c t) h:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [trace,ih (fun j hj=>live j (by omega))]
    cases eq:M.table[code (read (run M c t))] with
    | none=>exact False.elim (live t (Nat.lt_succ_self t) eq)
    | some a=>exact single M exit handler _ _ eq h bits
theorem approach (M:WordSimulation.MultiTape.Machine q k B) (exit handler) (c d:Config q k B) (T h:ℕ) (bits:ℕ→Bool)
    (end_:run M c T=d):
    ∃u≤T,trace (extended (H:=H) M exit handler) bits (embed H c h) u=embed H d h ∧
      ∀j≤u,trace (extended (H:=H) M exit handler) bits (embed H c h) j=embed H (run M c j) h:=by
  classical
  have found:∃j,run M c j=d:=⟨T,end_⟩
  let u:=Nat.find found;have bound:u≤T:=Nat.find_min' found end_;have hit:run M c u=d:=Nat.find_spec found
  have ordinary (j:ℕ) (before:j<u):M.table[code (read (run M c j))]≠none:=by
    intro stopped
    have e:run M c u=run M c j:=by rw [show u=j+(u-j) by omega,Sequential.run_add,Sequential.halted_run M _ stopped]
    exact Nat.find_min found before (e.symm.trans hit)
  have all_ (j:ℕ) (le_:j≤u):=follows (H:=H) M exit handler c j h bits (fun i hi=>ordinary i (hi.trans_le le_))
  exact ⟨u,bound,(all_ u le_rfl).trans (congrArg (fun q=>embed H q h) hit),all_⟩
#print axioms approach
end Paper7.QuantumFairPhysical
