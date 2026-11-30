import Paper7.CircuitRaceAlgorithms
import Paper7.CircuitBlocksRaceDirect

/-! The D3 race on a run-time list of original partitions of one original
circuit. Both available methods are actual proved ordinary machines: D2
recursion and direct edge enumeration. No answer or cost certificate is
present in the input. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Race
open SharedCircuit TruthCNF NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Core where
  w:ℕ
  g:ℕ
  program:Program (Gate (Fin w)) g
  output:Fin g

def Core.count (c:Core):ℕ:=Nat.card {x:Fin c.w→Bool//c.program.run (Gate.value x) c.output=true}
def Core.answer (c:Core):Word:=NativeCRTIntegerFile.file (c.w+2) (c.count:ℤ)

structure Plan (c:Core) where
  blocks:ℕ
  owners:Owners c.w c.g blocks
  labels:blocks≤c.w+c.g

def Plan.partition {c:Core} (x:Plan c):Partition:=
  ⟨c.w,c.g,x.blocks,x.owners,c.program,c.output,x.labels⟩

structure Candidate (c:Core) where
  plan:Plan c
  direct:Bool

def Candidate.entry {c:Core} (x:Candidate c):CircuitRace.Entry 2:=
  ⟨if x.direct then 1 else 0,x.plan.partition.original⟩
def Candidate.main {c:Core} (x:Candidate c):ℕ:=x.plan.partition.main
def source {c:Core} (xs:List (Candidate c)):Word:=
  Scratch.Map.media id ((xs.map Candidate.entry).map CircuitRace.Entry.file)
def size {c:Core} (xs:List (Candidate c)):ℕ:=(source xs).length+(xs.map Candidate.main).sum

theorem measured_member {c:Core} (xs:List (Candidate c)) (x:Candidate c) (hx:x∈xs):x.main≤size xs:=by
  have single:∀(ys:List (Candidate c)),x∈ys→x.main≤(ys.map Candidate.main).sum:=by
    intro ys
    induction ys with
    | nil=>simp
    | cons y ys ih=>
      intro member;rcases List.mem_cons.mp member with eq|rest
      · subst y;simp only [List.map_cons,List.sum_cons];omega
      · have:=ih rest;simp only [List.map_cons,List.sum_cons];omega
  exact (single xs hx).trans (Nat.le_add_left ..)

structure Methods (alg:Fin 2→Routine) where
  A:ℕ
  e:ℕ
  B:ℕ
  d:ℕ
  C:ℝ
  nonnegative:0≤C
  recursive:∀x:Partition,∃t:ℕ,
    (t:ℝ)≤(A*(x.main+1)^e:ℕ)*(1+(2:ℝ)^x.height)*(2:ℝ)^(C*x.charge) ∧
    (alg 0).takes x.original x.outputFile t (A*(x.main+1)^e)
  exhaustive:∀x:Partition,∃t≤B*(x.main+1)^d*(1+2^x.height)*(1+2^x.M),
    (alg 1).takes x.original x.outputFile t (B*(x.main+1)^d)

theorem counting_methods:∃alg:Fin 2→Routine,Nonempty (Methods alg):=by
  obtain ⟨R,r,A,e,C,C0,recursive_⟩:=Deployment.original
  obtain ⟨D,o,B,d,direct_⟩:=direct_original
  let alg:=fun i:Fin 2=>if i=0 then (⟨R,r⟩:Routine) else ⟨D,o⟩
  refine ⟨alg,⟨A,e,B,d,C,C0,?_,?_⟩⟩
  · intro x;simpa only [alg,if_pos rfl,Routine.takes] using recursive_ x
  · intro x;simpa only [alg,show (1:Fin 2)≠0 from by decide,if_false,Routine.takes] using direct_ x

theorem Methods.bounded {alg:Fin 2→Routine} (methods:Methods alg):
    ∃L l:ℕ,∀(c:Core) (x:Candidate c),∃t,
      (alg x.entry.method).takes x.entry.input c.answer t (L*(x.main+1)^l):=by
  have fee:PolyBound (fun n=>methods.A*(n+1)^methods.e+methods.B*(n+1)^methods.d):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨L,l,pay⟩:=fee
  refine ⟨L,l,?_⟩
  intro c x
  have total:methods.A*(x.main+1)^methods.e+methods.B*(x.main+1)^methods.d≤L*(x.main+1)^l:=pay x.main
  cases flag:x.direct with
  | false=>
    obtain ⟨t,_,done⟩:=methods.recursive x.plan.partition
    have cap:methods.A*(x.plan.partition.main+1)^methods.e≤L*(x.main+1)^l:=by
      change methods.A*(x.main+1)^methods.e≤_;omega
    refine ⟨t,?_⟩
    simpa only [Candidate.entry,flag,Bool.false_eq_true,if_false] using space_mono done cap
  | true=>
    obtain ⟨t,_,done⟩:=methods.exhaustive x.plan.partition
    have cap:methods.B*(x.plan.partition.main+1)^methods.d≤L*(x.main+1)^l:=by
      change methods.B*(x.main+1)^methods.d≤_;omega
    refine ⟨t,?_⟩
    simpa only [Candidate.entry,flag,if_true] using space_mono done cap

theorem original:
    ∃alg:Fin 2→Routine,Nonempty (Methods alg) ∧ ∃L l:ℕ,
      (∀(c:Core) (x:Candidate c),∃t,(alg x.entry.method).takes x.entry.input c.answer t (L*(x.main+1)^l)) ∧
      ∃R:Decider,∃r:Fin R.k,∃A e:ℕ,∀(c:Core) (xs:List (Candidate c)),xs≠[]→
        let P:=A*(size xs+1)^e
        ∃u,FileCall.Returns R r (Fields.word (source xs)) (Fields.word c.answer) u P ∧
          ∀x∈xs,∀t,(alg x.entry.method).takes x.entry.input c.answer t (L*(x.main+1)^l)→u≤P*(t+1):=by
  obtain ⟨alg,⟨methods⟩⟩:=counting_methods
  obtain ⟨L,l,bounded⟩:=methods.bounded
  obtain ⟨R,r,B,b,race⟩:=CircuitRace.algorithms (alg 0) alg
  have fee:PolyBound (fun n=>B*(n+L*(n+1)^l+1)^b):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=fee
  refine ⟨alg,⟨methods⟩,L,l,bounded,R,r,A,e,?_⟩
  intro c xs nonempty
  let W:=L*(size xs+1)^l
  have room (x:Candidate c) (hx:x∈xs):L*(x.main+1)^l≤W:=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (measured_member xs x hx) 1) _)
  let menu:CircuitRace.Menu alg:={
    items:=xs.map Candidate.entry
    nonempty:=by intro eq;exact nonempty (List.map_eq_nil_iff.mp eq)
    answer:=c.answer
    workspace:=W
    valid:=by
      intro z hz;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
      obtain ⟨t,done⟩:=bounded c x
      exact ⟨t,space_mono done (room x hx)⟩ }
  obtain ⟨u,returned,compare⟩:=race menu
  let Q:=B*((source xs).length+W+1)^b
  let P:=A*(size xs+1)^e
  have cap:Q≤P:=by
    have sub:(source xs).length≤size xs:=Nat.le_add_right ..
    exact (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right sub W) 1) b)).trans (pay (size xs))
  change FileCall.Returns R r (Fields.word (source xs)) (Fields.word c.answer) u Q at returned
  refine ⟨u,space_mono returned cap,?_⟩
  intro x hx t done
  have got:=compare x.entry (List.mem_map.mpr ⟨x,hx,rfl⟩) t (space_mono done (room x hx))
  change u≤Q*(t+1) at got
  exact got.trans (Nat.mul_le_mul_right _ cap)

end Paper7.CircuitBlocks.Boundary.Deployment.Race
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.original
