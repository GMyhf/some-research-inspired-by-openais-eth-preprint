import VisitedTrimFixture24

namespace SharpETH.Crosswalk.Setup
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open Turing
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section

abbrev Sym := Option Bool
abbrev TapeB := Tape Sym
abbrev Instr := Turing.TM0.Stmt Sym
abbrev St (M : PrimitiveMachine) := Fin 5 ⊕ Fin M.stateCount
def ix (M : PrimitiveMachine) := Fintype.equivFin (St M)
def inputScan (M : PrimitiveMachine) (presence : Fin M.tapeCount) (s : St M) : Fin M.tapeCount :=
  match s with
  | .inr q => M.scan q
  | .inl p => if p = 1 ∨ p = 2 ∨ p = 4 then presence else M.inputTape

def tick (M : PrimitiveMachine) (s : St M) (v : Sym) : Bool ⊕ (St M × Instr) :=
  match s with
  | .inr p => (M.transition p v).map id (fun z => (.inr z.1,z.2))
  | .inl p =>
    if p = 0 then
      if v.isSome then .inr (.inl 1,.move .right) else .inr (.inl 3,.move .left)
    else if p = 1 then .inr (.inl 2,.write (some true))
    else if p = 2 then .inr (.inl 0,.move .right)
    else if p = 3 then
      if v.isSome then .inr (.inl 4,.move .left) else .inr (.inr M.start,.move .right)
    else .inr (.inl 3,.move .left)

/-- Five initializer states followed by the given controller's unchanged table
up to mere reindexing of states. No extra tape beyond the supplied presence index. -/
def prepend (M : PrimitiveMachine) (presence : Fin M.tapeCount) : PrimitiveMachine where
  tapeCount := M.tapeCount
  stateCount := Fintype.card (St M)
  inputTape := M.inputTape
  start := ix M (.inl 0)
  scan q := inputScan M presence ((ix M).symm q)
  transition q h := (tick M ((ix M).symm q) h).map id (fun z => (ix M z.1,z.2))

def banks {α : Type} (M : PrimitiveMachine) (flag : Fin M.tapeCount) (a b base : α) :
    Fin M.tapeCount → α := fun i => if i = M.inputTape then a else if i = flag then b else base

@[simp] theorem banks_val {α : Type} (M : PrimitiveMachine) (f : Fin M.tapeCount) (a b z : α) :
    banks M f a b z M.inputTape = a := by simp [banks]
@[simp] theorem banks_flag {α : Type} {M : PrimitiveMachine} {f : Fin M.tapeCount} (hf : f ≠ M.inputTape) (a b z : α) :
    banks M f a b z f = b := by simp [banks,hf]
@[simp] theorem update_bank_val {α : Type} (M : PrimitiveMachine) (f : Fin M.tapeCount) (a b z v : α) :
    Function.update (banks M f a b z) M.inputTape v = banks M f v b z := by
  funext i; by_cases hi : i=M.inputTape <;> simp [banks,Function.update,hi]
@[simp] theorem update_bank_flag {α : Type} {M : PrimitiveMachine} {f : Fin M.tapeCount} (hf : f ≠ M.inputTape) (a b z v : α) :
    Function.update (banks M f a b z) f v = banks M f a v z := by
  funext i; by_cases hi : i=f
  · subst i; simp [banks,hf]
  · simp [banks,Function.update,hi]

def blank : TapeB := Tape.mk₁ []
def atPC (M : PrimitiveMachine) (f : Fin M.tapeCount) (s : St M) (a b : TapeB) (p q : ℤ)
    (c : LocatedCfg (prepend M f)) : Prop :=
  c.config.state=.inr (ix M s) ∧ c.config.tapes=banks M f a b blank ∧ c.position=banks M f p q 0

def action (u : Instr) (t : TapeB) : TapeB := match u with
  | .write a => t.write a | .move d => t.move d

theorem step_data {M : PrimitiveMachine} {f : Fin M.tapeCount} {s v : St M} {a b : TapeB} {p q : ℤ}
    {c : LocatedCfg (prepend M f)} (hc : atPC M f s a b p q c) (u : Instr)
    (hsel : inputScan M f s = M.inputTape) (hgo : tick M s a.head = .inr (v,u)) :
    ∃ d, locatedStep (prepend M f) c = some d ∧ atPC M f v (action u a) b (p+headDisplacement u) q d := by
  obtain ⟨hs,ht,hp⟩ := hc
  have hscan : (prepend M f).scan (ix M s)=M.inputTape := by simpa [prepend] using hsel
  have htick : (prepend M f).transition (ix M s) ((c.config.tapes ((prepend M f).scan (ix M s))).head) =
      .inr (ix M v,u) := by simp [prepend,ht,hsel,hgo]
  let next : (prepend M f).Cfg := ⟨.inr (ix M v),banks M f (action u a) b blank⟩
  have hstep : (prepend M f).step c.config = some next := by
    simp only [PrimitiveMachine.step,hs]; rw [htick,hscan,ht]; cases u <;> simp [next,action]
  have hloc : locatedStep (prepend M f) c=some (c.monitor next) := by simp [locatedStep,hstep]
  exact ⟨_,hloc,by simp [LocatedCfg.monitor,hs,htick,next],by simp [LocatedCfg.monitor,hs,htick,next],
    by simpa [hscan,hp] using locatedStep_position_action hloc hs htick⟩

theorem step_flag {M : PrimitiveMachine} {f : Fin M.tapeCount} (hf : f ≠ M.inputTape) {s v : St M}
    {a b : TapeB} {p q : ℤ} {c : LocatedCfg (prepend M f)} (hc : atPC M f s a b p q c) (u : Instr)
    (hsel : inputScan M f s = f) (hgo : tick M s b.head = .inr (v,u)) :
    ∃ d, locatedStep (prepend M f) c = some d ∧ atPC M f v a (action u b) p (q+headDisplacement u) d := by
  obtain ⟨hs,ht,hp⟩ := hc
  have hscan : (prepend M f).scan (ix M s)=f := by simpa [prepend] using hsel
  have htick : (prepend M f).transition (ix M s) ((c.config.tapes ((prepend M f).scan (ix M s))).head) =
      .inr (ix M v,u) := by simp [prepend,ht,hsel,hgo,hf]
  let next : (prepend M f).Cfg := ⟨.inr (ix M v),banks M f a (action u b) blank⟩
  have hstep : (prepend M f).step c.config = some next := by
    simp only [PrimitiveMachine.step,hs]; rw [htick,hscan,ht]; cases u <;> simp [next,action,hf]
  have hloc : locatedStep (prepend M f) c=some (c.monitor next) := by simp [locatedStep,hstep]
  exact ⟨_,hloc,by simp [LocatedCfg.monitor,hs,htick,next],by simp [LocatedCfg.monitor,hs,htick,next],
    by simpa [hscan,hp,hf] using locatedStep_position_action hloc hs htick⟩

/-- Tape with reversed left part, current head at start of r. -/
def cut (l r : List Bool) : TapeB := Tape.mk₂ (l.map some) (r.map some)
def ones (l : List Bool) := l.map (fun _ => true)

@[simp] theorem cut_cons_head (l r : List Bool) (b : Bool) : (cut l (b::r)).head=some b := rfl
@[simp] theorem cut_nil_head (l : List Bool) : (cut l []).head=none := rfl
@[simp] theorem cut_move_right (l r : List Bool) (b : Bool) :
    (cut l (b::r)).move .right = cut (b::l) r := by
  simp [cut,Tape.mk₂,Tape.mk',Tape.move,ListBlank.cons_mk]
@[simp] theorem cut_move_left (l r : List Bool) (b : Bool) :
    (cut (b::l) r).move .left = cut l (b::r) := by
  rw [←cut_move_right l r b,Tape.move_right_left]
@[simp] theorem cut_before_left_head (r : List Bool) : ((cut [] r).move .left).head = none := rfl
@[simp] theorem cut_flag_write (l : List Bool) : (cut l []).write (some true) = cut l [true] := rfl
@[simp] theorem cut_start (r : List Bool) : cut [] r = Tape.mk₁ (r.map some) := rfl
@[simp] theorem ones_nil : ones []=[] := rfl
@[simp] theorem ones_cons (x : Bool) (w : List Bool) : ones (x::w)=true::ones w := rfl

theorem rewind (M : PrimitiveMachine) (f : Fin M.tapeCount) (hf : f ≠ M.inputTape)
    (l r : List Bool) (c : LocatedCfg (prepend M f))
    (hc : atPC M f (.inl 3) ((cut l r).move .left) (cut (ones l) (ones r))
      ((l.length : ℤ)-1) (l.length : ℤ) c) :
    ∃ e, Trace (locatedStep (prepend M f)) (2*l.length+1) c e ∧
      atPC M f (.inr M.start) (cut [] (l.reverse++r)) (cut [] (ones (l.reverse++r))) 0 0 e := by
  induction l generalizing r c with
  | nil =>
    obtain ⟨e,he,ha⟩ := step_data (v:=.inr M.start) hc (.move .right) (by simp [inputScan])
      (by rw [cut_before_left_head]; rfl)
    exact ⟨e,by simpa using Trace.cons he (.refl _),
      by simpa [action,headDisplacement,Tape.move_left_right] using ha⟩
  | cons b l ih =>
    have hsel : inputScan M f (.inl 3)=M.inputTape := by simp [inputScan]
    obtain ⟨d,hd,hD⟩ := step_data (v:=.inl 4) hc (.move .left) hsel (by simp [tick])
    have hsel' : inputScan M f (.inl 4)=f := by simp [inputScan]
    obtain ⟨g,hg,hG⟩ := step_flag (v:=.inl 3) hf hD (.move .left) hsel' (by simp [tick])
    have eG : atPC M f (.inl 3) ((cut l (b::r)).move .left) (cut (ones l) (ones (b::r)))
        ((l.length : ℤ)-1) (l.length : ℤ) g := by
      simpa [action,headDisplacement,Int.natCast_succ] using hG
    obtain ⟨e,he,ea⟩:=ih (b::r) g eG
    exact ⟨e,by convert Trace.cons hd (.cons hg he) using 1,
      by simpa [List.reverse_cons,List.append_assoc] using ea⟩

theorem scan (M : PrimitiveMachine) (f : Fin M.tapeCount) (hf : f ≠ M.inputTape)
    (l r : List Bool) (c : LocatedCfg (prepend M f))
    (hc : atPC M f (.inl 0) (cut l r) (cut (ones l) []) (l.length : ℤ) (l.length : ℤ) c) :
    ∃ e, Trace (locatedStep (prepend M f)) (3*r.length+1+2*(l.length+r.length)+1) c e ∧
      atPC M f (.inr M.start) (cut [] (l.reverse++r)) (cut [] (ones (l.reverse++r))) 0 0 e := by
  induction r generalizing l c with
  | nil =>
    obtain ⟨d,hd,hD⟩:=step_data (v:=.inl 3) hc (.move .left) (by simp [inputScan]) (by simp [tick])
    have pre : atPC M f (.inl 3) ((cut l []).move .left) (cut (ones l) (ones []))
        ((l.length : ℤ)-1) (l.length : ℤ) d := by simpa [action,headDisplacement] using hD
    obtain ⟨e,he,ea⟩:=rewind M f hf l [] d pre
    exact ⟨e,by convert Trace.cons hd he using 1 <;> simp <;> omega, ea⟩
  | cons b r ih =>
    obtain ⟨d,hd,hD⟩:=step_data (v:=.inl 1) hc (.move .right) (by simp [inputScan]) (by simp [tick])
    obtain ⟨g,hg,hG⟩:=step_flag (v:=.inl 2) hf hD (.write (some true)) (by simp [inputScan]) (by simp [tick])
    obtain ⟨u,hu,hU⟩:=step_flag (v:=.inl 0) hf hG (.move .right) (by simp [inputScan]) (by simp [tick])
    have pre : atPC M f (.inl 0) (cut (b::l) r) (cut (ones (b::l)) [])
        ((b::l).length : ℤ) ((b::l).length : ℤ) u := by
      simpa [action,headDisplacement,Int.natCast_succ] using hU
    obtain ⟨e,he,ea⟩ := ih (b::l) u pre
    exact ⟨e,by convert Trace.cons hd (.cons hg (.cons hu he)) using 1 <;> simp <;> omega,
      by simpa [List.reverse_cons,List.append_assoc] using ea⟩

/-- The actual prefix program on the actual located initial configuration.
It preserves the logical value tape and all other untouched tapes, installs
a true bit on the presence tape at exactly the input cells, restores all
physical heads to coordinate zero and enters the original controller.
Every execution prefix, including this setup, has linear visited space. -/
theorem prepare (M : PrimitiveMachine) (f : Fin M.tapeCount) (hf : f ≠ M.inputTape)
    (w : List Bool) :
    ∃ e, Trace (locatedStep (prepend M f)) (5*w.length+2) (locatedInit (prepend M f) w) e ∧
      atPC M f (.inr M.start) (Tape.mk₁ (w.map some)) (Tape.mk₁ ((ones w).map some)) 0 0 e ∧
      ∀ (j : Nat) (d : LocatedCfg (prepend M f)), j ≤ 5*w.length+2 →
        Trace (locatedStep (prepend M f)) j (locatedInit (prepend M f) w) d →
        visitedSpace d ≤ M.tapeCount*(11*w.length+5) := by
  have h : atPC M f (.inl 0) (cut [] w) (cut (ones []) []) (0:ℤ) 0 (locatedInit (prepend M f) w) := by
    refine ⟨rfl,?_,?_⟩
    · funext i; by_cases hi : i = M.inputTape <;> by_cases hf' : i=f <;>
        simp [locatedInit,PrimitiveMachine.init,prepend,banks,hi,hf',hf,blank,cut_start,ones_nil]
    · funext i;simp [locatedInit,banks]
  obtain ⟨e,he,ea⟩ := scan M f hf [] w _ (by simpa using h)
  refine ⟨e,?_,?_,?_⟩
  · convert he using 1 <;> simp <;> omega
  · simpa using ea
  · intro j d hj tr
    have b := locatedTrace_space_le_of_length tr
    change visitedSpace d ≤ M.tapeCount*(w.length+2*j+1) at b
    exact b.trans (Nat.mul_le_mul_left _ (by omega))

#print axioms prepare



/-- Reindex the running states of M; halting answers remain unchanged. -/
def pack {M : PrimitiveMachine} (f : Fin M.tapeCount) (c : M.Cfg) : (prepend M f).Cfg :=
  ⟨c.state.map id (fun q => ix M (.inr q)),c.tapes⟩

def embed {M : PrimitiveMachine} (f : Fin M.tapeCount) (c : LocatedCfg M) : LocatedCfg (prepend M f) :=
  ⟨pack f c.config,c.position,c.lower,c.upper⟩

@[simp] theorem embed_space {M : PrimitiveMachine} (f : Fin M.tapeCount) (c : LocatedCfg M) :
    visitedSpace (embed f c) = visitedSpace c := rfl

/-- Full step commutation, including halts, head positions and both historical
visited endpoints. No reset of the space ledger occurs at the phase change. -/
theorem embed_step {M : PrimitiveMachine} (f : Fin M.tapeCount) (c : LocatedCfg M) :
    locatedStep (prepend M f) (embed f c) = (locatedStep M c).map (embed f) := by
  obtain ⟨⟨s,t⟩,p,l,u⟩ := c
  cases s with
  | inl b => rfl
  | inr q =>
    cases h : M.transition q (t (M.scan q)).head with
    | inl b => simp [locatedStep, LocatedCfg.monitor, PrimitiveMachine.step, prepend,
        inputScan, tick, embed, pack, h]
    | inr a => obtain ⟨q',a⟩:=a
               simp [locatedStep, LocatedCfg.monitor, PrimitiveMachine.step, prepend,
                 inputScan, tick, embed, pack, h]

theorem embed_trace {M : PrimitiveMachine} (f : Fin M.tapeCount)
    {c d : LocatedCfg M} {n : Nat} (h : Trace (locatedStep M) n c d) :
    Trace (locatedStep (prepend M f)) n (embed f c) (embed f d) := by
  induction h with
  | refl => exact .refl _
  | cons hs _ ih => exact .cons (by rw [embed_step, hs]; rfl) ih

/-- The registered ordinary-machine input, with the historical interval
accumulated by prologue execution, never a freely reinitialized counter. -/
def ready (M : PrimitiveMachine) (f : Fin M.tapeCount) (w : List Bool)
    (l u : Fin M.tapeCount → ℤ) : LocatedCfg M :=
  ⟨⟨.inr M.start,banks M f (Tape.mk₁ (w.map some)) (Tape.mk₁ ((ones w).map some)) blank⟩,
    fun _ => 0,l,u⟩

theorem prepare_ready (M : PrimitiveMachine) (f : Fin M.tapeCount) (hf : f ≠ M.inputTape)
    (w : List Bool) :
    ∃ l u : Fin M.tapeCount → ℤ,
      Trace (locatedStep (prepend M f)) (5*w.length+2) (locatedInit (prepend M f) w)
        (embed f (ready M f w l u)) ∧
      (∀ (j : Nat) (d : LocatedCfg (prepend M f)), j ≤ 5*w.length+2 →
         Trace (locatedStep (prepend M f)) j (locatedInit (prepend M f) w) d →
         visitedSpace d ≤ M.tapeCount*(11*w.length+5)) := by
  obtain ⟨e,h,⟨hs,ht,hp⟩,sp⟩:=prepare M f hf w
  refine ⟨e.lower,e.upper,?_,sp⟩
  have E : e=embed f (ready M f w e.lower e.upper) := by
    obtain ⟨⟨s,t⟩,p,l,u⟩:=e
    change s = _ at hs
    change t = _ at ht
    change p = _ at hp
    subst s; subst t; subst p
    have hz : banks M f (0:ℤ) 0 0 = fun _ => 0 := by funext i; simp [banks]
    simp [ready,embed,pack,hz]
  rw [←E]; exact h

#print axioms prepare_ready
#print axioms embed_step
#print axioms embed_trace


/-- Running the augmented controller after entry never takes a branch of the
initializer. This elimination rule works also on arbitrary prefix traces. -/
theorem reflect_trace {M : PrimitiveMachine} (f : Fin M.tapeCount) {c : LocatedCfg M}
    {d : LocatedCfg (prepend M f)} {n : ℕ}
    (h : Trace (locatedStep (prepend M f)) n (embed f c) d) :
    ∃ e, Trace (locatedStep M) n c e ∧ d=embed f e := by
  induction n generalizing c d with
  | zero => cases h; exact ⟨_,.refl _,rfl⟩
  | succ n ih =>
    cases h with
    | cons hs ht =>
      cases hh : locatedStep M c with
      | none => simp [embed_step,hh] at hs
      | some e =>
        rw [embed_step,hh] at hs
        have eq:=Option.some.inj hs
        rw [←eq] at ht
        obtain ⟨z,hz,eq'⟩:=ih ht
        exact ⟨z,.cons hh hz,eq'⟩

/-- Componentwise provenance of visited endpoints at a finite official
input prefix. Used when stitching multiple independently charged phases. -/
theorem initial_prefix_envelope {M : PrimitiveMachine} {w : List Bool} {n : ℕ} {c : LocatedCfg M}
    (tr : Trace (locatedStep M) n (locatedInit M w) c) (i : Fin M.tapeCount) :
    -(n:ℤ) ≤ c.lower i ∧ c.upper i ≤ (w.length:ℤ)+n := by
  apply locatedTrace_envelope_of_margin tr (le_rfl : n≤n) (fun _ => -(n:ℤ))
    (fun _ => (w.length:ℤ)+n) _ _ i
  · intro k; simp only [locatedInit, Int.ofNat_eq_natCast]; split_ifs <;> omega
  · intro k; change -(n:ℤ)+n ≤ 0 ∧ (0:ℤ)≤ w.length+n-n; omega

#print axioms reflect_trace
#print axioms initial_prefix_envelope

end
end SharpETH.Crosswalk.Setup
