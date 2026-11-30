import Paper7.NativeValuePublicLagrange
import Paper7.NativePublicNumberFiles

/-! Generate the actual dyadic mesh candidates and their original point
files from the parent. Their real source precision and positive retained
level supply a legal default address for excluded candidates. -/
noncomputable section
namespace Paper7.NativeValueOracle.PublicSweep
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf
open NativeDfsSchedule NativePhysicalSlots CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
set_option maxHeartbeats 600000
def raw (b:Level):Files.Word:=b.z.rooted
abbrev N (b:Level):=2^(b.s.a+1)
abbrev Ix:=Σb:Level,Fin (N b)
def request (i:Ix):Files.Word:=pair (raw i.1) (tally i.2.val)
def kept (i:Ix):Bool:=Point.Menu.keep i.1.s.a i.1.z.u i.2
def pick (i:Ix):i.1.z.points:=if h:kept i=true then ⟨Point.Menu.slot i.2,(Point.Menu.retained _).mp ((member ..).mpr h)⟩ else i.1.mesh.parent.t
def target (i:Ix):PublicLagrange.At:=⟨i.1,pick i⟩

theorem choose_eq (i:Ix):(pick i).val.val=if kept i then i.2.val else 1:=by
  by_cases h:kept i=true
  · rw [pick,dif_pos h,if_pos h];exact Point.Menu.val_slot _
  · rw [pick,dif_neg h,if_neg h];exact i.1.mesh.parent.one

theorem half:Prints raw (fun b=>tally (2^b.s.a)):=(copy raw).second.then_ ((Recovery.headers 1).reindex (fun b:Level=>b.mesh.parent))
theorem depth_:Prints raw (fun b=>tally b.z.u):=(copy raw).second.then_ ((Recovery.headers 3).reindex (fun b:Level=>b.mesh.parent))
theorem high:Prints raw (fun b=>tally (N b)):=by
  apply (half.tallyAdd half).congr;intro b;apply congrArg tally;simp [N,pow_succ,Nat.mul_two]
theorem divisor:Prints raw (fun b=>tally (2^b.z.u)):=by
  apply NativePublicNumbers.power_from raw (fun b=>b.z.u) (fun b=>2^b.s.a) _ depth_ half
  intro b;apply Nat.pow_le_pow_right (by decide)
  exact Point.coordinate (l:=(b.s.scale/b.s.delta).log2) (j:=b.s.depth)

theorem flag:Prints request (fun i=>[kept i]):=by
  let s:=request;let a:=fun i:Ix=>i.2.val;let d:=fun i:Ix=>2^i.1.z.u
  have digit:Prints s (fun i=>tally (a i)):=(copy s).second
  have D:Prints s (fun i=>tally (d i)):=(copy s).first.then_ (divisor.reindex Sigma.fst)
  have q:=NativePublicNumbers.quotient_from s a d (fun _=>Nat.two_pow_pos _) digit D
  have m:=ChoiceGrid.multiply q D
  apply ((m.both digit).then_ (lessThan _ _)).congr
  intro i;apply congrArg (fun t=>[t]);apply Bool.eq_iff_iff.mpr
  simp only [tally,List.length_replicate,kept,Point.Menu.keep,decide_eq_true_eq]
  change a i/d i*d i<a i ↔ a i%d i≠2^i.1.s.a%d i
  have divides:d i∣2^i.1.s.a:=pow_dvd_pow 2 (Point.coordinate (l:=(i.1.s.scale/i.1.s.delta).log2) (j:=i.1.s.depth))
  rw [Nat.mod_eq_zero_of_dvd divides];have divmod:=Nat.mod_add_div (a i) (d i)
  rw [Nat.mul_comm (d i)] at divmod;omega

theorem numbered:Prints request (fun i=>tally (pick i).val.val):=by
  apply (MaskFile.choose flag (copy request).second (constant request (tally 1))).congr;intro i
  rw [choose_eq];cases kept i <;>rfl

theorem source:Prints request (fun i=>PublicLagrange.raw (target i)):=
  (copy request).first.first.both ((copy request).first.second.both numbered)

end Paper7.NativeValueOracle.PublicSweep
#print axioms Paper7.NativeValueOracle.PublicSweep.source
#print axioms Paper7.NativeValueOracle.PublicSweep.flag
