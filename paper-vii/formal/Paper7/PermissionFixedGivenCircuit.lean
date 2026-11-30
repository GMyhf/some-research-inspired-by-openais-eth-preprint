import Paper7.PermissionFixedExposedQuery

/-! With all ordinary circuit input bits pinned, the two prescribed
negative-one readings of the physically printed fixed-shape instance
are exactly the value of the given circuit on those bits. -/
noncomputable section
namespace Paper7.PermissionFixedGivenCircuit
open SharedCircuit WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree NativeBinary
open PermissionFixedProgramBytes PermissionFixedProgramMachine PermissionFixedTotalMachine PermissionFixedTotalModels
open PermissionFixedExposedQuery PermissionFixedPhysicalMap PermissionFixedSyntax
open scoped Classical
def description (p:Program (BoolGate (Fin s)) s) (o:Fin s):Desc s:=fun i=>UniversalOutput.description p o i.val
def source (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):Instance:=⟨s,0,description p o,x⟩
theorem read_ (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):
    witness (description p o) x ↔ p.run (BoolGate.interpret x) o=true:=by
  constructor
  · rintro ⟨q,r,src,h⟩
    have equal:actual p o x=actual q r x:=congrArg (fun d=>PermissionFixedProgramBytes.file s (UniversalCodec.width s) d x) (funext src)
    let S:Term 0:=.constant s;let B:Term 0:=.constant (UniversalCodec.width s);let v:Fin 0→ℕ:=Fin.elim0
    have lhs:=executed S B v s rfl rfl p o x
    have rhs:=executed S B v s rfl rfl q r x
    rw [←lhs,equal,rhs,h]
  · intro h;exact ⟨p,o,fun _=>rfl,h⟩
theorem counted (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool):
    (source p o x).count=(p.run (BoolGate.interpret x) o).toNat:=by
  let Z:={y:Fin 0→Bool // witness (description p o) (Fin.append x y)}
  change Nat.card Z=_
  have eq (y:Fin 0→Bool):Fin.append x y=x:=by rw [Fin.append_right_nil x y rfl];rfl
  cases h:p.run (BoolGate.interpret x) o with
  | false=>
    haveI:IsEmpty Z:=⟨fun y=>by have a:=y.property;rw [eq,read_,h] at a;contradiction⟩
    exact Nat.card_of_isEmpty
  | true=>exact Nat.card_of_subsingleton (⟨Fin.elim0,by rw [eq,read_];exact h⟩:Z)
theorem original:∃C e:ℕ,Computed PermissionFixedTotalHost.raw (file_ C e) ∧
    ∀(s:ℕ) (p:Program (BoolGate (Fin s)) s) (o:Fin s) (x:Fin s→Bool) (depth P H dt:ℕ),
      let I:=source p o x;let G:=core_ I C e;let g:=layout I C e;let w:=PermissionExposedRun.precision G P H dt
      let pol:=fun _:ExposureSeats.Units g.slot=>true
      (PermissionExposedWord.child G g.slot g.good g.l g.c g.load 0 pol (w-1+1) depth).val%2=(p.run (BoolGate.interpret x) o).toNat ∧
      (PermissionExposedProbe.probe G g.slot g.good pol (w-1+1)).val%2=(p.run (BoolGate.interpret x) o).toNat:=by
  obtain ⟨C,e,print_,reads⟩:=PermissionFixedExposedQuery.original
  refine ⟨C,e,print_,?_⟩;intro s p o x depth P H dt
  obtain ⟨a,b,_⟩:=reads (source p o x) depth P H dt
  have val_:(source p o x).count%2=(p.run (BoolGate.interpret x) o).toNat:=by
    rw [counted];cases p.run (BoolGate.interpret x) o <;>rfl
  exact ⟨a.trans val_,b.trans val_⟩
#print axioms original
end Paper7.PermissionFixedGivenCircuit
end
