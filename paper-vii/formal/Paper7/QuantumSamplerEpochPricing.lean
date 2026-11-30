import Paper7.QuantumSamplerNodeCharges
import Paper7.QuantumSamplerPhysicalRoutes

/-! The genuine file sweep and six local feedback transitions are
charged to the incoming and outgoing bytes. The exponential core is
paid only on the fresh-node call and never appears in the space bound. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open QuantumFairPhysical NativeDfsControl NativeDfsControl.Exchange NativeDfsControl.Exchange.Controller
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def LocalBudget [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ):Prop:=
  ∀p:Packet,let L:=rawSize p.original;let P:=C*(L+p.depth+1)^e;let H:=invoice p.original*(C*(L+1)^e)
    ∃t≤P+p.charge H,FileCall.Returns D o (Fields.word p.file) (Fields.word p.out) t P
def basic (C e n:ℕ):=120*(490*(n+1)+1)+28*(C*(n+1)^e)
def core [GateTariff] (C e:ℕ) (i:QuantumKernelRequest.Source):=28*(invoice i*(C*(rawSize i+1)^e))
theorem source_pay [GateTariff] (D:Decider) (o:Fin D.k) (C e:ℕ) (run_:LocalBudget D o C e) (p:Packet)
    (k:ℕ) (inside:p.depth≤k) (mark:Bool) (tail:List Bool) (actual:p.out=mark::tail):
    let P:=basic C e (rawSize p.original+k);let H:=core C e p.original
    ∃t W,fee p.body tail t+6≤P+credited p*H ∧ max (room p.body tail W) 6≤P ∧
      FileCall.Returns D o (Fields.word (false::p.body)) (Fields.word (mark::tail)) t W:=by
  obtain ⟨t,time,done_⟩:=run_ p
  let n:=rawSize p.original+k
  let ns:=rawSize p.original+p.depth;let H0:=invoice p.original*(C*(rawSize p.original+1)^e)
  have size:p.body.length≤160*(n+1):=by
    have h:=original_size p;change p.body.length+1≤160*(ns+1) at h;dsimp only [n,ns] at *;omega
  have dest:tail.length≤330*(n+1):=by
    have h:=outbound p;rw [actual] at h;change tail.length+1≤330*(ns+1) at h
    dsimp only [n,ns] at *;omega
  have pow_:C*(ns+1)^e≤C*(n+1)^e:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by dsimp only [n,ns];omega) e)
  change t≤C*(ns+1)^e+p.charge H0 at time
  have clk:=fee_bound p.body tail t
  have mem:=room_bound p.body tail (C*(ns+1)^e)
  have charge_:28*(p.charge H0)=credited p*core C e p.original:=by rw [charge_mul];unfold core;dsimp only [H0];ring
  refine ⟨t,C*(ns+1)^e,?_,?_,?_⟩
  · change fee p.body tail t+6≤basic C e n+credited p*core C e p.original
    unfold basic;omega
  · change max (room p.body tail (C*(ns+1)^e)) 6≤basic C e n
    unfold basic;omega
  · rw [←actual];exact done_

def Sufficient (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (origin:PhysicalState D o) (goal:PhysicalState D o) (time space:ℕ):Prop:=
  ∃u≤time,stays (fair D o) w origin u space ∧ trace (fair D o) w origin u=goal
theorem stays_mono {M:Machine Q k B} {w} {o:State Q k B} {v S T:ℕ} (a:stays M w o v S) (h:S≤T):stays M w o v T:=by
  intro j hj i;have u:=a j hj i;omega
theorem within_join {D:Decider} {o:Fin D.k} {w} {x y z:PhysicalState D o} {a b P:ℕ}
    (one:Sufficient D o w x y a P) (two:Sufficient D o w y z b P):
    Sufficient D o w x z (a+b) P:=by
  obtain ⟨u,hu,s,h⟩:=one;obtain ⟨v,hv,t,f⟩:=two
  refine ⟨u+v,Nat.add_le_add hu hv,?_,by rw [split,h];exact f⟩
  exact (Nat.max_self P) ▸ joined _ _ _ _ _ _ _ _ h s t
#print axioms source_pay
end Paper7.QuantumSamplingBranch
end
