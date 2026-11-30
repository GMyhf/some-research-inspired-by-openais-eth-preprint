import Paper7.NativeMersenneCEPinRecords
import Paper7.NativeDfsRawFiles

/-! The pin-setting transducer starts with the graph-only layout. It
measures the true pointer widths, the slot count and the Mersenne
threshold, and emits the matching's original pinned endpoint records.
Its first stage is the same conditional-expectation graph printer. -/
noncomputable section
namespace Paper7.NativeMersenne.GraphFirst.PinFile
open NativeBinary NativePhysicalSlots NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
open NativeDfsControl NativeDfsControl.Files ModeLabels NativePhysicalSlots.Packing
open Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeGraphWriter

def extended (v:Fin 3→ℕ) (w pw K q k:ℕ):Fin 8→ℕ:=extend (extend (extend (extend (extend v w) pw) K) q) k
def values (s:ℕ):Fin 8→ℕ:=extended (raw s) (Scale.edges s).size (totalPackets s).size (Scale.side s) (Scale.sq s) (Scale.k s)
def params:Params 8:=⟨room (.var 0) (.var 1) (.var 2),.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 7⟩
def output:Plan 8:=emit params

def findK:Plan 7:=Reader.equalChoice (((.constant 64:Term 8).times (.var 6)).times ((.var 7:Term 8).plus (.constant 1))) (.var 5) output
def findQ:Plan 6:=Reader.equalChoice ((.constant 2:Term 7).times ((.var 6:Term 7).times (.var 6))) (.var 1) findK
def findSide:Plan 5:=choosePower limit.up.up limit.up.up (.var 1) findQ
def findPackWidth:Plan 4:=chooseWidth limit.up limit.up (.var 2) findSide
def script:Plan 3:=chooseWidth limit limit (.var 0) findPackWidth

theorem selects (s:ℕ) (m:ℤ→Bool) (C:ℕ) (grid:Powers m (count s) (count s) C):
    text_ (count s) m C script (raw s)=text_ (count s) m C output (values s):=by
  let v:=raw s;let E:=Scale.edges s;let P:=totalPackets s;let K:=Scale.side s
  let a:=Scale.a s;let q:=Scale.sq s;let k:=Scale.k s;let U:=count s
  let w:=extend v E.size;let b:=extend w P.size;let h:=extend b K;let z:=extend h q
  obtain ⟨_,rooms,ab,sq,kb⟩:=budget s
  have mb:E<U:=by dsimp only [E,U];omega
  have pb:P<U:=by dsimp only [P,U];omega
  have sb:K<U:=by change _<count s;change _<count s at rooms;change 2^(Scale.a s)<_;omega
  have u1:limit.up.eval w=U:=Term.lifted ..
  have u2:limit.up.up.eval b=U:=(Term.lifted ..).trans u1
  have one:text_ U m C script v=text_ U m C findPackWidth w:=choose_width limit limit (.var 0) findPackWidth v m C grid mb
  have two:text_ U m C findPackWidth w=text_ U m C findSide b:=by
    have step:=choose_width limit.up limit.up (.var 2) findSide w m C (by rwa [u1]) (u1 ▸ pb)
    rw [u1] at step;exact step
  have three:text_ U m C findSide b=text_ U m C findQ h:=by
    have step:=choose_power limit.up.up limit.up.up (.var 1) findQ b m C (by rwa [u2]) (u2 ▸ ab.le) (u2 ▸ sb)
    rw [u2] at step;exact step
  have four:text_ U m C findQ h=text_ U m C findK z:=by
    apply Reader.equality _ _ _ U m C q h sq
    intro i;simp only [Term.times_value]
    change 2*(i*i)=2*(q^2)↔i=q
    rw [Nat.mul_right_inj (by decide:2≠0),←pow_two];exact Nat.pow_left_inj (by decide:2≠0)
  have five:text_ U m C findK z=text_ U m C output (values s):=by
    apply Reader.equality _ _ _ U m C k z kb
    intro i;simp only [Term.times_value]
    change 64*q*(i+1)=K↔i=k
    have nonzero:64*q≠0:=Nat.ne_of_gt (by dsimp only [q,Scale.sq];positivity)
    have identity:K=64*q*(k+1):=(Scale.scaled s).2.2.1
    rw [identity,Nat.mul_right_inj nonzero];omega
  exact one.trans (two.trans (three.trans (four.trans five)))

theorem from_layout:
    ∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
      ∀s,Fields.bits (F (layout (id:Fin (Scale.edges s)→Fin (Scale.edges s)) id (Scale.a s)
        (fun _=>false) (fun _=>false)))=records s (rowSpin s) (colSpin s):=by
  let pre:=PermissionExposedPublicPowers.family limit limit;let cap:=PermissionExposedPublicPowers.top limit limit
  obtain ⟨D,o,F,A,e,price,read_⟩:=physical (by decide:3≤252) pre script limit cap
  refine ⟨D,o,F,A,e,price,?_⟩
  intro s
  let v:=raw s;let xs:=bytes s;let mem:=Interpreter.rows 0 (memory xs) (pre.rows v);let C:=cap.eval v;let U:=count s
  obtain ⟨payload,rooms,_,_,_⟩:=budget s
  have positive:0<U:=by change 0<count s;omega
  obtain ⟨grid,prior⟩:=power_grid limit limit v (memory xs)
  have g:Powers mem U U C:=grid
  have keep:agree U mem (memory xs):=prior
  have capRoom:U≤C:=by
    change limit.eval v≤limit.eval v+((PermissionExposedPublicPowers.inc limit).times (PermissionExposedPublicPowers.inc limit)).eval v
    omega
  have complete:view mem 0 xs.length=xs:=
    (view_congr _ _ _ _ (fun i hi=>by simpa only [Nat.zero_add] using keep i (hi.trans_le payload))).trans (memory_view xs)
  have data:=view_split mem 0 (old s) (codes s) complete
  have bank:params.limit.eval (values s)=U:=rfl
  have seen:Seen s params (values s) mem C:=⟨bank ▸ g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,bank ▸ rooms,
    payload.trans capRoom,data.1,by simpa only [Nat.zero_add] using data.2⟩
  apply (read_ v xs positive).trans
  apply (selects s mem C g).trans
  exact original_records s params (values s) mem C seen

theorem graph_then_pins:
    ∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
      ∀s,Fields.bits (F (rawLayout s (fun _=>false) (fun _=>false)))=records s (rowSpin s) (colSpin s):=by
  obtain ⟨D,o,F,A,e,first_,printed⟩:=graph_printer
  obtain ⟨M,m,G,B,b,second_,pins⟩:=from_layout
  obtain ⟨L,l,fee⟩:=NativeGraphProgram.composed first_ second_
  refine ⟨_,_,G∘F,L,l,fee,?_⟩
  intro s;change Fields.bits (G (F _))=_;rw [printed];exact pins s

end Paper7.NativeMersenne.GraphFirst.PinFile
#print axioms Paper7.NativeMersenne.GraphFirst.PinFile.from_layout
#print axioms Paper7.NativeMersenne.GraphFirst.PinFile.graph_then_pins
