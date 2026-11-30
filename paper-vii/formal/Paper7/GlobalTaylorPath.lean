import Paper7.GlobalTaylorOriginal

/-! A private observer returns the complete discrete decision, including
any selected address, cache key, layout and literal payload. Only its
local certificate at a reached zero-input decision is required. The other
successors are genuine alternative code and are never required to be
legal. Eager execution fails at its first undefined reciprocal. -/
noncomputable section
namespace Paper7.GlobalTaylor.Path
open SharedCircuit NumericalPrecision Dyadic
open scoped Classical
variable {I B:Type}

inductive Code (I B:Type):ℕ→Type 1
  | stop {n:ℕ} (i:Fin n):Code I B n
  | gate {n:ℕ} (g:Gate I n) (rest:Code I B (n+1)):Code I B n
  | see {n:ℕ} (radius:ℕ) (get:(I→ℚ)→(Fin n→ℚ)→B) (next:B→Code I B n):Code I B n

structure Out (I B:Type) where
  n:ℕ
  prog:Program (Gate I) n
  port:Fin n
  decisions:List B

def drive (x:I→ℚ):{n:ℕ}→Code I B n→Program (Gate I) n→Out I B
  | _,.stop i,p=>⟨_,p,i,[]⟩
  | _,.gate g rest,p=>drive x rest (p.push g)
  | _,.see _ get next,p=>
      let v:=get x (run x p)
      let tail:=drive x (next v) p
      {tail with decisions:=v::tail.decisions}

def exec (x:I→ℚ):{n:ℕ}→Code I B n→Program (Gate I) n→Option (Out I B)
  | _,.stop i,p=>some ⟨_,p,i,[]⟩
  | _,.gate g rest,p=>if admissible x (run x p) g then exec x rest (p.push g) else none
  | _,.see _ get next,p=>
      let v:=get x (run x p)
      (exec x (next v) p).map fun tail=>{tail with decisions:=v::tail.decisions}

def Certified (b:ℕ):{n:ℕ}→Code I B n→Program (Gate I) n→Prop
  | _,.stop _,_=>True
  | _,.gate g rest,p=>Certified b rest (p.push g)
  | _,.see r get next,p=>
      r≤b ∧ (∀x z,(∀i,Error rational r (x i) 0)→(∀i,Error rational r (z i) (run 0 p i))→get x z=get 0 (run 0 p)) ∧
      Certified b (next (get 0 (run 0 p))) p

theorem initial_program {n:ℕ} (c:Code I B n) (p:Program (Gate I) n):
    Q p∣Q (drive 0 c p).prog ∧ (legal 0 (drive 0 c p).prog→legal 0 p):=by
  induction c with
  | stop=>exact ⟨dvd_refl _,id⟩
  | gate g _ ih=>
    have ⟨d,l⟩:=ih (p.push g);exact ⟨(dvd_mul_right ..).trans d,fun h=>(l h).1⟩
  | see _ get _ ih=>exact ih (get 0 (run 0 p)) p

theorem prefix_order {q r:ℕ} (qpos:0<r) (d:q∣r):padicValNat 2 q≤padicValNat 2 r:=
    (padicValNat_dvd_iff_le qpos.ne').mp (pow_padicValNat_dvd.trans d)

theorem frozen {n:ℕ} (c:Code I B n) (p:Program (Gate I) n) (dir:I→ℤ) (h b:ℕ)
    (cert:Certified b c p) (valid:legal 0 (drive 0 c p).prog)
    (scale:max 1 b+padicValNat 2 (Q (drive 0 c p).prog)≤h):
    exec (fun i=>(2:ℚ)^h*(dir i:ℚ)) c p=some (drive 0 c p):=by
  let x:I→ℚ:=fun i=>(2:ℚ)^h*(dir i:ℚ)
  induction c with
  | stop=>rfl
  | gate g rest ih=>
    have ppos:0<Q (p.push g):=(products _).1
    have pr:=initial_program rest (p.push g)
    have pre:=prefix_order (products (drive 0 rest (p.push g)).prog).1 pr.1
    have sc:max 1 b+padicValNat 2 (Q (drive 0 rest (p.push g)).prog)≤h:=scale
    have hr:1≤(h:ℤ)-padicValNat 2 (Q (p.push g)):=by omega
    have at_:=Local.numeric_legal (p.push g) (pr.2 valid) dir ((2:ℚ)^h/Q (p.push g)) (at_mono rational hr (Local.scale_value ppos h).ge)
    rw [Local.ordinary_input] at at_
    · change (if admissible x (run x p) g then exec x rest (p.push g) else none)=_
      rw [if_pos at_.2];exact ih _ cert valid sc
    · exact ppos
  | see r get next ih=>
    let v:=get 0 (run 0 p)
    have sc:max 1 b+padicValNat 2 (Q (drive 0 (next v) p).prog)≤h:=scale
    have pr:=initial_program (next v) p
    have pre:=prefix_order (products (drive 0 (next v) p).prog).1 pr.1
    have pos:0<Q p:=(products p).1
    have rr:r≤b:=cert.1
    have hr:1≤(h:ℤ)-padicValNat 2 (Q p):=by omega
    have small:(r:ℤ)≤(h:ℤ)-padicValNat 2 (Q p):=by omega
    have raw (i:I):Error rational r (x i) 0:=by
      change At rational r ((2:ℚ)^h*(dir i:ℚ)-0);rw [sub_zero]
      exact at_mono rational (by omega:(r:ℤ)≤(h:ℤ)+0) (at_mul rational (pow_value rational normalized h).ge (whole_int rational (dir i)))
    have regs (i:Fin _):Error rational r (run x p i) (run 0 p i):=by
      have ne:=Local.register_near p (pr.2 valid) dir ((2:ℚ)^h/Q p) hr (Local.scale_value pos h).ge i
      rw [Local.ordinary_input _ pos] at ne;exact at_mono rational small ne
    have same:get x (run x p)=v:=cert.2.1 x _ raw regs
    change (exec x (next (get x (run x p))) p).map _=some _
    rw [same,ih v p cert.2.2 valid sc];rfl

end Paper7.GlobalTaylor.Path
#print axioms Paper7.GlobalTaylor.Path.frozen
