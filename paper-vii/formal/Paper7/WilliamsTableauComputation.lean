import Paper7.WilliamsTableauCells

namespace Paper7.WilliamsTableau
open WilliamsHierarchy WordSimulation.MultiTape ReductionLanguages
def trace (p:Program) (x:Input) (v:ℕ→Bool) (t:ℕ):=p.observed x (clip v 0 t)
theorem trace_zero (p:Program) (x:Input) (v:ℕ→Bool):trace p x v 0=p.D.initial x:=rfl
theorem trace_succ (p:Program) (x:Input) (v:ℕ→Bool) (t:ℕ):trace p x v (t+1)=p.advance (trace p x v t) (v t):=by
  unfold trace Program.observed;rw [clip_add,clip_one,p.follow_append,Nat.zero_add];rfl
theorem range_ (p:Program) (x:Input) (v:ℕ→Bool) (t:ℕ) (i:Fin p.D.k):
    -(t:ℤ)≤(trace p x v t).head i ∧ (trace p x v t).head i≤t:=by
  induction t with
  | zero=>change -(0:ℤ)≤0 ∧ (0:ℤ)≤0;norm_num
  | succ t ih=>
    rw [trace_succ];change _≤(trace p x v t).head i+displacement _ ∧ (trace p x v t).head i+displacement _≤_
    unfold displacement;split <;>(try split) <;>push_cast <;>omega

def ordinal (R:ℕ) (z:ℤ) (lo:-(R:ℤ)≤z) (hi:z≤R) (room:2*R<2^d):Cell d:=
  ⟨(z+R).toNat,by omega⟩
theorem ordinal_pos (R:ℕ) (z:ℤ) (lo:-(R:ℤ)≤z) (hi:z≤R) (room:2*R<2^d):
    pos R (ordinal R z lo hi room)=z:=by change ((z+R).toNat:ℤ)-R=z;rw [Int.toNat_of_nonneg (by omega)];omega

def actual (p:Program) (x:Input) (v:ℕ→Bool) (T d:ℕ) (fit:2*T<2^d) (t:Fin (T+1)):Row p d:=
  let C:=trace p x v t.val
  ⟨C.register,fun i=>ordinal T (C.head i) (by have:=range_ p x v t.val i;have:=t.isLt;dsimp only [C];omega)
       (by have:=range_ p x v t.val i;have:=t.isLt;dsimp only [C];omega) fit,
     fun i z=>C.tape i (pos T z),fun i=>C.tape i (C.head i),v t.val⟩
theorem actual_eq (p:Program) (x:Input) (v:ℕ→Bool) (T d:ℕ) (fit:2*T<2^d) (t:Fin (T+1)):
    (actual p x v T d fit t).agrees T (trace p x v t.val):=by
  refine ⟨rfl,fun i=>?_,fun _ _ _=>rfl⟩
  have h:=range_ p x v t.val i;have lim:=t.isLt
  exact ordinal_pos T _ (by omega) (by omega) fit
theorem actual_read (p:Program) (x:Input) (v:ℕ→Bool) (T d:ℕ) (fit:2*T<2^d) (t:Fin (T+1)):
    ∀z,(actual p x v T d fit t).reads z:=by
  rintro z i rfl b;apply congrArg (fun h=>(trace p x v t.val).tape i h b)
  exact ((actual_eq p x v T d fit t).2.1 i).symm

abbrev History (p:Program) (d T:ℕ):=Fin (T+1)→Row p d
def Valid {p:Program} {d T:ℕ} (x:Input) (H:History p d T):Prop:=
    (∀z,(H 0).initial T x z) ∧ (∀t z,(H t).reads z) ∧
    (∀t:Fin T,∀z,(H t.castSucc).next (H t.succ) T z) ∧ (H (Fin.last T)).final

theorem exact (p:Program) (x:Input) (d T:ℕ) (fit:2*T<2^d):
    (∃H:History p d T,Valid x H)↔p.acceptsWithin x T:=by
  constructor
  · rintro ⟨H,ini,reads,next,ret⟩
    let v:=fun i:Fin T=>(H i.castSucc).pick
    let b:=extend v
    have state (i:Fin (T+1)):(H i).agrees T (trace p x b i.val):=by
      induction i using Fin.induction with
      | zero=>exact ((H 0).start_iff T x).mp ini
      | succ i ih=>
        have go:=((H i.castSucc).step_iff (H i.succ) T (trace p x b i.val) ih (reads i.castSucc)).mp (next i)
        rw [Fin.val_succ,trace_succ];have bit:b i.val=(H i.castSucc).pick:=dif_pos i.isLt
        rw [bit];exact go
    have yes:=((H (Fin.last T)).end_iff T (trace p x b T) (state _) (reads _)).mp ret
    refine ⟨v,?_⟩;unfold Program.accepts
    change p.halt (p.observed x (clip (extend v) 0 T)) ∧ (p.observed x (clip (extend v) 0 T)).register p.D.accept=true at yes
    rw [extension] at yes;exact yes
  · rintro ⟨v,yes⟩
    let b:=extend v;let H:=actual p x b T d fit
    refine ⟨H,((H 0).start_iff T x).mpr (actual_eq ..),actual_read p x b T d fit,?_,?_⟩
    · intro t;apply ((H t.castSucc).step_iff (H t.succ) T (trace p x b t.val) (actual_eq ..) (actual_read p x b T d fit t.castSucc)).mpr
      have go:=actual_eq p x b T d fit t.succ;rw [Fin.val_succ,trace_succ] at go;exact go
    · apply ((H (Fin.last T)).end_iff T (trace p x b T) (actual_eq ..) (actual_read p x b T d fit (Fin.last T))).mpr
      unfold trace b;rw [extension];exact yes
end Paper7.WilliamsTableau
#print axioms Paper7.WilliamsTableau.exact
