import Paper7.GlobalTaylorTradeoff
import Paper7.WordMultiTapeComposition

/-! A native implementation has one actual finite transition table.
A control record is a block of physical tape bits. The price of acquiring
a branch is the total number of transitions in its measured segments.
Only local, reached type, cache, guard, and readout obligations are required. -/
noncomputable section
namespace Paper7.GlobalTaylor.Path.Native
open SharedCircuit WordSimulation.MultiTape
open scoped Classical
variable {I:Type} {q tapes width:ℕ}
local notation "Cfg" => Config q tapes width
abbrev Label:=List Bool

def word (w:Cfg) (t:Fin tapes) (j:Fin width) (start:ℤ) (length:ℕ):Label:=
    (List.range length).map fun i=>w.tape t (start+i) j

structure Host (I:Type) (q tapes width:ℕ) where
  machine:Machine q tapes width
  gateTicks:{n:ℕ}→Gate I n→Config q tapes width→ℕ
  seeTicks:{n:ℕ}→ℕ→((I→ℚ)→(Fin n→ℚ)→Label)→Config q tapes width→ℕ
  stopTicks:{n:ℕ}→Fin n→Config q tapes width→ℕ
  tape:Fin tapes
  bit:Fin width
  block:Config q tapes width→ℤ×ℕ

def Host.label (M:Host I q tapes width) (w:Cfg):Label:=word w M.tape M.bit (M.block w).1 (M.block w).2

structure Result (I:Type) (q tapes width:ℕ) where
  route:Out I Label
  endState:Config q tapes width
  ticks:ℕ

def Host.execute (M:Host I q tapes width):{n:ℕ}→Code I Label n→Program (Gate I) n→Cfg→Result I q tapes width
  | _,.stop i,p,w=>let a:=M.stopTicks i w;⟨⟨_,p,i,[]⟩,WordSimulation.MultiTape.run M.machine w a,a⟩
  | _,.gate g rest,p,w=>
      let a:=M.gateTicks g w
      let z:=M.execute rest (p.push g) (WordSimulation.MultiTape.run M.machine w a)
      {z with ticks:=a+z.ticks}
  | _,.see r get next,p,w=>
      let a:=M.seeTicks r get w
      let v:=WordSimulation.MultiTape.run M.machine w a
      let b:=M.label v
      let z:=M.execute (next b) p v
      {z with route:={z.route with decisions:=b::z.route.decisions},ticks:=a+z.ticks}

theorem actual_time (M:Host I q tapes width) {n:ℕ} (code:Code I Label n) (p:Program (Gate I) n) (w:Cfg):
    (M.execute code p w).endState=WordSimulation.MultiTape.run M.machine w (M.execute code p w).ticks:=by
  induction code generalizing w with
  | stop=>rfl
  | gate g rest ih=>
    let a:=M.gateTicks g w;let v:=WordSimulation.MultiTape.run M.machine w a
    change (M.execute rest (p.push g) v).endState=WordSimulation.MultiTape.run M.machine w (a+_)
    rw [ih,Sequential.run_add]
  | see r get next ih=>
    let a:=M.seeTicks r get w;let v:=WordSimulation.MultiTape.run M.machine w a
    change (M.execute (next (M.label v)) p v).endState=WordSimulation.MultiTape.run M.machine w (a+_)
    rw [ih,Sequential.run_add]

/-- The invariant ranges over concrete machine configurations, so it
can record the nominal precision and provenance of each word and cache.
The evidence for one instruction compares just its successor state. -/
abbrev Invariant (I:Type) (q tapes width:ℕ):= {n:ℕ}→Program (Gate I) n→Config q tapes width→Prop

def Host.Implements (M:Host I q tapes width) (x:I→ℚ) (valid:Invariant I q tapes width)
    (terminal:{n:ℕ}→Program (Gate I) n→Fin n→Cfg→Prop):
    {n:ℕ}→Code I Label n→Program (Gate I) n→Prop
  | _,.stop i,p=>∀w,valid p w→terminal p i (WordSimulation.MultiTape.run M.machine w (M.stopTicks i w))
  | _,.gate g rest,p=>(∀w,valid p w→valid (p.push g) (WordSimulation.MultiTape.run M.machine w (M.gateTicks g w))) ∧
      M.Implements x valid terminal rest (p.push g)
  | _,.see r get next,p=>(∀w,valid p w→let v:=WordSimulation.MultiTape.run M.machine w (M.seeTicks r get w)
      valid p v ∧ M.label v=get x (GlobalTaylor.run x p)) ∧
      M.Implements x valid terminal (next (get x (GlobalTaylor.run x p))) p

theorem implementation (M:Host I q tapes width) (x:I→ℚ) (ok:Invariant I q tapes width)
    (terminal:{n:ℕ}→Program (Gate I) n→Fin n→Cfg→Prop) {n:ℕ} (code:Code I Label n) (p:Program (Gate I) n) (w:Cfg)
    (laws:M.Implements x ok terminal code p) (start:ok p w):
    let z:=M.execute code p w
    z.route=drive x code p ∧ terminal z.route.prog z.route.port z.endState:=by
  induction code generalizing w with
  | stop=>exact ⟨rfl,laws w start⟩
  | gate g rest ih=>exact ih (p.push g) _ laws.2 (laws.1 w start)
  | see r get next ih=>
    let v:=WordSimulation.MultiTape.run M.machine w (M.seeTicks r get w)
    have hv:ok p v ∧ M.label v=get x (GlobalTaylor.run x p):=laws.1 w start
    change ({(M.execute (next (M.label v)) p v).route with decisions:=M.label v::(M.execute (next (M.label v)) p v).route.decisions})=_
      ∧ terminal (M.execute (next (M.label v)) p v).route.prog (M.execute (next (M.label v)) p v).route.port (M.execute (next (M.label v)) p v).endState
    rw [hv.2]
    obtain ⟨eq_,last⟩:=ih (get x (GlobalTaylor.run x p)) p v laws.2 hv.1
    refine ⟨by rw [eq_];rfl,last⟩

theorem drive_of_exec {n:ℕ} (c:Code I Label n) (p:Program (Gate I) n) (x:I→ℚ) (v:Out I Label)
    (h:exec x c p=some v):drive x c p=v:=by
  induction c generalizing v with
  | stop=>exact Option.some.inj h
  | gate g rest ih=>
    dsimp only [exec] at h;split at h
    · exact ih _ v h
    · contradiction
  | see r get next ih=>
    let k:=get x (GlobalTaylor.run x p)
    change (exec x (next k) p).map _=some v at h
    cases eq_:exec x (next k) p with
    | none=>rw [eq_] at h;contradiction
    | some z=>
      have hz:=ih k p z eq_
      rw [eq_] at h;change some _=some v at h
      change {drive x (next k) p with decisions:=k::(drive x (next k) p).decisions}=v
      rw [hz];exact Option.some.inj h

theorem original {n:ℕ} (M:Host I q tapes width) (code:Code I Label n) (p:Program (Gate I) n) (dir:I→ℤ) (h b:ℕ)
    (cert:Certified b code p) (good:legal 0 (drive 0 code p).prog)
    (scale_:max 1 b+padicValNat 2 (Q (drive 0 code p).prog)≤h)
    (ok:Invariant I q tapes width) (terminal:{n:ℕ}→Program (Gate I) n→Fin n→Cfg→Prop) (w:Cfg)
    (laws:M.Implements (fun i=>(2:ℚ)^h*(dir i:ℚ)) ok terminal code p) (start:ok p w):
    let z:=M.execute code p w
    z.route=drive 0 code p ∧ terminal z.route.prog z.route.port z.endState ∧
      z.endState=WordSimulation.MultiTape.run M.machine w z.ticks:=by
  let x:I→ℚ:=fun i=>(2:ℚ)^h*(dir i:ℚ)
  have z:=implementation M x ok terminal code p w laws start
  exact ⟨z.1.trans (drive_of_exec code p x _ (frozen code p dir h b cert good scale_)),z.2,actual_time ..⟩

end Paper7.GlobalTaylor.Path.Native
#print axioms Paper7.GlobalTaylor.Path.Native.original
