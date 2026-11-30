import Paper7.QuantumSamplerPhysicalCompare
import Paper7.QuantumOneWayBorn

/-! A successful finite prefix of the source sampler produces the very
same word on every extending stream of the finite local machine, with
the consumed cursor bounded by the supplied prefix length. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages QuantumDyadic QuantumOutputs QuantumSampler QuantumOneWay QuantumSurd
def measuredWord:(m:ℕ)→Bits m→List Bool
  | 0,_=>[]
  | m+1,(b,t)=>b::measuredWord m t
theorem measured_basis (m:ℕ) (y:Bits m):measuredWord m y=List.ofFn (QuantumOutputs.bits m y):=by
  induction m with
  | zero=>simp [measuredWord]
  | succ m ih=>rcases y with ⟨b,y⟩;rw [measuredWord,List.ofFn_succ,bits_zero,ih];rfl
theorem physical_run (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o) (ok:FullyRuns D o)
    (m:ℕ) (f:Frame) (rem_:f.pre.length+m=f.i.n) (bs:List Bool) (off:ℕ) (actual:covers w off bs)
    (entered:Reached D o w root (.fresh_ f) off):
    ∀y:Bits m,(controller (query f.i.gs f.i.x) m f.pre (query f.i.gs f.i.x f.pre) bs).2=some y →
      ∃j≤off+bs.length,Emitted D o w root (f.pre++measuredWord m y) j:=by
  induction m generalizing f bs off with
  | zero=>
    intro y _;cases y
    have nr:¬f.pre.length<f.i.n:=by omega
    have stop:(Packet.fresh_ f).out=true::true::f.pre:=by change f.out=_;rw [Frame.out,dif_neg nr];rfl
    exact ⟨off,Nat.le_add_right ..,by simpa only [measuredWord,List.append_nil] using reaches_end D o w root _ _ off ok entered stop⟩
  | succ m ih=>
    have short:f.pre.length<f.i.n:=by omega
    let z:=f.node short;let q:=query f.i.gs f.i.x
    let runNext:=fun b v=>controller q m (f.pre++[b]) (q (f.pre++[b])) v
    let cont:=fun (d:Decision) (v:List Bool)=>match d with
      | .zero=>report false (runNext false v)
      | .one=>report true (runNext true v)
      | .more=>(1,none)
    let win:=off+bs.length
    let holds:=fun r:ℕ×Option (Bits (m+1))=>∀y,r.2=some y→∃j≤win,Emitted D o w root (f.pre++measuredWord (m+1) y) j
    have sub_:sub (q f.pre) (q (f.pre++[false]))=q (f.pre++[true]):=QuantumMassStage.next_original f.i.gs f.i.x f.pre short true
    have eq:controller q (m+1) f.pre (q f.pre) bs=QuantumOneWay.read (q f.pre) (q (f.pre++[false])) cont 0 0 bs:=by
      rw [controller];simp only [sub_];rfl
    change holds (controller q (m+1) f.pre (q f.pre) bs)
    rw [eq]
    apply scan D o w root ok z cont holds win ?_ ?_ bs [] off (.fresh_ f) rfl actual entered z.fresh_same
    · intro b j v room agree at_
      have len:(z.afterBit b).pre.length+m=(z.afterBit b).i.n:=by
        change (f.pre++[b]).length+m=f.i.n;simp;omega
      have returned:=ih (z.afterBit b) len v j agree at_
      intro y hy
      have report_:(report b (runNext b v)).2=some y:=by
        cases b <;>exact hy
      cases h:(runNext b v).2 with
      | none=>simp [report,h] at report_
      | some tail=>
        have e:(b,tail)=y:=by simpa only [report,h,Option.map_some,Option.some.injEq] using report_
        subst y
        obtain ⟨j',cap,out⟩:=returned tail h
        refine ⟨j',by omega,?_⟩
        simpa only [Node.afterBit,Frame.node,z,measuredWord,List.append_assoc,List.singleton_append] using out
    · intro y impossible;cases impossible
#print axioms physical_run
end Paper7.QuantumSamplingBranch
end
