import Paper7.NormalBarrierPaidTime

/-! Physical selection between time-bounded ordinary programs without
an assumed polynomial entry workspace. Only the selected branch runs. -/
noncomputable section
namespace Paper7.NormalBarrier.Paid
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {α : Type} {src out : α→Word} {gas : α→ℕ}

theorem from_prints (run_:Prints src out) (pos:∀a,0<gas a):Paid src out gas:=
  of_timed (DensePacketRing.Timed.from_prints run_ pos)

theorem partition {L R : Type} (mark : α→Bool) (flag : Prints src (fun a=>[mark a]))
    (l : L→α) (r : R→α) (pos : ∀a,0<gas a)
    (left : Paid (src∘l) (out∘l) (gas∘l)) (right : Paid (src∘r) (out∘r) (gas∘r))
    (cover : ∀a,(∃i,a=l i ∧ mark a=false) ∨ ∃i,a=r i ∧ mark a=true) : Paid src out gas := by
  have lp:=Paid.pre (dropOne (fun _:L=>false) (src∘l)) left (fun i=>pos (l i))
  have rp:=Paid.pre (dropOne (fun _:R=>true) (src∘r)) right (fun i=>pos (r i))
  obtain ⟨D,d,A,e,lf⟩:=lp
  obtain ⟨V,v,B,b,rf⟩:=rp
  let tagged:=fun a=>mark a::src a
  have poly:PolyBound (fun n=>3*n+7+(A*(n+1)^e+B*(n+1)^b)):=by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=poly
  have joined:Paid tagged out gas:=by
    refine ⟨Choice.program D d V v,Choice.output D d V v,C,c,fun a=>?_⟩
    let n:=(tagged a).length
    let P:=A*(n+1)^e+B*(n+1)^b
    have run_:∃t≤gas a*P,if Choice.Ports.observed (Fields.word (tagged a)) then
        FileCall.Returns V v (Fields.word (tagged a)) (Fields.word (out a)) t (gas a*P)
      else FileCall.Returns D d (Fields.word (tagged a)) (Fields.word (out a)) t (gas a*P):=by
      rw [show Choice.Ports.observed (Fields.word (tagged a))=mark a from Choice.observed_bit ..]
      rcases cover a with ⟨i,rfl,no⟩|⟨i,rfl,yes⟩
      · rw [no]
        obtain ⟨t,time,ret⟩:=lf i
        have small:A*((false::src (l i)).length+1)^e≤P:=Nat.le_add_right _ _
        exact ⟨t,time.trans (Nat.mul_le_mul_left _ small),by simpa only [tagged,no] using space_mono ret (time.trans (Nat.mul_le_mul_left _ small))⟩
      · rw [yes]
        obtain ⟨t,time,ret⟩:=rf i
        have small:B*((true::src (r i)).length+1)^b≤P:=Nat.le_add_left _ _
        exact ⟨t,time.trans (Nat.mul_le_mul_left _ small),by simpa only [tagged,yes] using space_mono ret (time.trans (Nat.mul_le_mul_left _ small))⟩
    obtain ⟨t,time,ret⟩:=run_
    obtain ⟨u,clock,done_⟩:=Choice.selected D d V v (Fields.word (tagged a)) (Fields.word (out a)) t (gas a*P) ret
    have bound:3*n+7+P≤C*(n+1)^c:=pay n
    have both:=Nat.mul_le_mul_left (gas a) bound
    have setup:3*n+7≤gas a*(3*n+7):=Nat.le_mul_of_pos_left _ (pos a)
    rw [Nat.mul_add] at both
    refine ⟨u,?_,time_space done_⟩
    · change u≤3*n+7+t at clock
      change u≤gas a*(C*(n+1)^c)
      omega
  exact Paid.pre (flag.append (copy src)) joined pos

end Paper7.NormalBarrier.Paid
#print axioms Paper7.NormalBarrier.Paid.partition
