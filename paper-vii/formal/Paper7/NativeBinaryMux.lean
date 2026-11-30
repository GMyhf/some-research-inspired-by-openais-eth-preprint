import Paper7.NativeBinaryBitwise
import Paper7.NativeBinaryView
import Paper7.NativeBinaryMapTemplate

/-! A real three-pass Boolean program selects two complete bit arrays
using one retained source bit. Both source arrays and the bit survive. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def muxRows (w a b flag d : ℕ):List Row:=
  maskRows w a flag d++mapRows w (fun i=>b+i) (fun _=>flag) (d+w) (fun x h=>x && !h)++
    joinRows w d (d+w) (d+2*w)

theorem mux_old (w a b flag d : ℕ) (m : ℤ→Bool) (j : ℕ) (hj:j<d):
    rows 0 m (muxRows w a b flag d) j=m j:=by
  simp only [muxRows,rows_append,maskRows,joinRows]
  rw [map_old w _ _ (d+2*w) _ _ j (by omega),map_old w _ _ (d+w) _ _ j (by omega),
    map_old w _ _ d _ _ j hj]

theorem mux_value (w a b flag d : ℕ) (m : ℤ→Bool) (ha:a+w≤d) (hb:b+w≤d) (hf:flag<d):
    view (rows 0 m (muxRows w a b flag d)) (d+2*w) w=
      if m flag then view m a w else view m b w:=by
  let p:=rows 0 m (maskRows w a flag d)
  let q:=rows 0 p (mapRows w (fun i=>b+i) (fun _=>flag) (d+w) (fun x h=>x && !h))
  have po (j : ℕ) (hj:j<d):p j=m j:=map_old w _ _ d _ m j hj
  have qo (j : ℕ) (hj:j<d+w):q j=p j:=map_old w _ _ (d+w) _ p j hj
  have av:view p d w=List.ofFn (fun i : Fin w=>m (a+i.val:ℕ) && m flag):=
    map_value w (fun i=>a+i) (fun _=>flag) d (· && ·) m
      (by intro i hi;change a+i<d;omega) (by intro i hi;exact hf)
  have bv:view q (d+w) w=List.ofFn (fun i : Fin w=>m (b+i.val:ℕ) && !(m flag)):=by
    rw [map_value w (fun i=>b+i) (fun _=>flag) (d+w) (fun x h=>x && !h) p
      (by intro i hi;change b+i<d+w;omega) (by intro i hi;change flag<d+w;omega)]
    congr 1
    funext i
    rw [po (b+i.val) (by have:=i.isLt;omega),po flag hf]
  have saved:view q d w=view p d w:=below_view p q (d+w) d w qo le_rfl
  have last_:=map_value w (fun i=>d+i) (fun i=>d+w+i) (d+2*w) (· || ·) q
    (by intro i hi;change d+i<d+2*w;omega) (by intro i hi;change d+w+i<d+2*w;omega)
  simp only [muxRows,rows_append,joinRows]
  change view (rows 0 q _) (d+2*w) w=_
  rw [last_]
  have left_:=view_field q d w _ (saved.trans av)
  have right_:=view_field q (d+w) w _ bv
  simp only [view_ofFn]
  cases bit:m flag <;> apply congrArg List.ofFn <;> funext i <;> rw [left_,right_,bit] <;> simp

def muxTemplate (w a b flag d : Term k):Family k:=
  .seq (.seq (maskTemplate w a flag d)
    (mapTemplate w (b.up.plus (.var (Fin.last k))) flag.up (d.plus w) (fun x h=>x && !h)))
    (mapTemplate w (d.up.plus (.var (Fin.last k))) ((d.plus w).up.plus (.var (Fin.last k)))
      (d.plus ((Term.constant 2).times w)) (· || ·))

theorem mux_template (w a b flag d : Term k) (v : Fin k→ℕ):
    (muxTemplate w a b flag d).rows v=muxRows (w.eval v) (a.eval v) (b.eval v) (flag.eval v) (d.eval v):=by
  simp only [muxTemplate,Family.rows,mask_template,map_template,Term.lifted,Term.plus,Term.times_value,
    Term.eval,Bin.eval,extend,Fin.lastCases_last,muxRows,joinRows]

#print axioms mux_value
#print axioms mux_template
end Paper7.NativeBinary
