import Paper7.NormalBarrierTimedComposition
import Paper7.NativeDfsPolynomialChoice

/-! A real branch executes only its selected potentially exponential
machine. Both branches retain one common time factor and polynomial
space; the all-empty batch is therefore a genuine zero-call branch. -/
noncomputable section
namespace Paper7.DensePacketRing.Timed
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {α : Type} {src out : α→Word} {gas : α→ℕ}

theorem from_prints (run_ : Prints src out) (pos : ∀a,0<gas a) : Timed src out gas := by
  obtain ⟨D,o,A,e,work⟩:=run_.returns
  refine ⟨D,o,A,e,fun a=>?_⟩
  obtain ⟨t,time,ret⟩:=work a
  exact ⟨t,time.trans (Nat.le_mul_of_pos_left _ (pos a)),space_mono ret time⟩

theorem partition {L R : Type} (mark : α→Bool) (flag : Prints src (fun a=>[mark a]))
    (l : L→α) (r : R→α) (pos : ∀a,0<gas a)
    (left : Timed (src∘l) (out∘l) (gas∘l)) (right : Timed (src∘r) (out∘r) (gas∘r))
    (cover : ∀a,(∃i,a=l i ∧ mark a=false) ∨ ∃i,a=r i ∧ mark a=true) : Timed src out gas := by
  have lp:=Timed.pre (dropOne (fun _:L=>false) (src∘l)) left (fun i=>pos (l i))
  have rp:=Timed.pre (dropOne (fun _:R=>true) (src∘r)) right (fun i=>pos (r i))
  obtain ⟨D,d,A,e,lf⟩:=lp
  obtain ⟨V,v,B,b,rf⟩:=rp
  let tagged:=fun a=>mark a::src a
  have poly:PolyBound (fun n=>3*n+7+(A*(n+1)^e+B*(n+1)^b)):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=poly
  have joined:Timed tagged out gas:=by
    refine ⟨Choice.program D d V v,Choice.output D d V v,C,c,fun a=>?_⟩
    let n:=(tagged a).length
    let P:=A*(n+1)^e+B*(n+1)^b
    have run_:∃t≤gas a*P,if Choice.Ports.observed (Fields.word (tagged a)) then
        FileCall.Returns V v (Fields.word (tagged a)) (Fields.word (out a)) t P
      else FileCall.Returns D d (Fields.word (tagged a)) (Fields.word (out a)) t P:=by
      rw [show Choice.Ports.observed (Fields.word (tagged a))=mark a from Choice.observed_bit ..]
      rcases cover a with ⟨i,rfl,no⟩|⟨i,rfl,yes⟩
      · rw [no]
        obtain ⟨t,time,ret⟩:=lf i
        have small:A*((false::src (l i)).length+1)^e≤P:=Nat.le_add_right _ _
        exact ⟨t,time.trans (Nat.mul_le_mul_left _ small),by simpa only [tagged,no] using space_mono ret small⟩
      · rw [yes]
        obtain ⟨t,time,ret⟩:=rf i
        have small:B*((true::src (r i)).length+1)^b≤P:=Nat.le_add_left _ _
        exact ⟨t,time.trans (Nat.mul_le_mul_left _ small),by simpa only [tagged,yes] using space_mono ret small⟩
    obtain ⟨t,time,ret⟩:=run_
    obtain ⟨u,clock,done_⟩:=Choice.selected D d V v (Fields.word (tagged a)) (Fields.word (out a)) t P ret
    have bound:3*n+7+P≤C*(n+1)^c:=pay n
    have both:=Nat.mul_le_mul_left (gas a) bound
    have setup:3*n+7≤gas a*(3*n+7):=Nat.le_mul_of_pos_left _ (pos a)
    rw [Nat.mul_add] at both
    refine ⟨u,?_,space_mono done_ ?_⟩
    · change u≤3*n+7+t at clock
      change u≤gas a*(C*(n+1)^c)
      omega
    · change max (3*n+5) P≤C*(n+1)^c;omega
  exact Timed.pre (flag.append (copy src)) joined pos

end Paper7.DensePacketRing.Timed
#print axioms Paper7.DensePacketRing.Timed.partition
