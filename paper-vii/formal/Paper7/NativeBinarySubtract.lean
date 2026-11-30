import Paper7.NativeBinaryMultiply

/-! Two's-complement subtraction with an actual complemented word,
carry reset, and ripple; no unbounded integer is held in a counter. -/
namespace Paper7.NativeBinary
open WordSimulation.MultiTape Interpreter Flat

def subRows (w a b d s : ℕ) : List Row:=complementRows w b d++addRows w a d (d+w) s true

theorem sub_old (w a b d s : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hs : d+2*w≤s) (j : ℕ) (hj : j<d) :
    rows 0 m (subRows w a b d s) j=m j := by
  rw [subRows,rows_append,add_old w a d (d+w) s _ true (by omega) le_rfl (by omega) j (by omega)]
  exact map_old w _ _ d _ m j hj

theorem sub_value (w a b d s x y : ℕ) (m : ℤ→Bool)
    (ha : a+w≤d) (hb : b+w≤d) (hs : d+2*w≤s) (hy : y<2^w)
    (ax : view m a w=BitStream.low w x []) (by_ : view m b w=BitStream.low w y []) :
    view (rows 0 m (subRows w a b d s)) (d+w) w=BitStream.low w (x+(2^w-1-y)+1) [] := by
  let v:=rows 0 m (complementRows w b d)
  have old (j : ℕ) (hj : j<d) : v j=m j:=map_old w _ _ d _ m j hj
  have av : view v a w=BitStream.low w x []:=(below_view m v d a w old ha).trans ax
  have bv : view v d w=BitStream.low w (2^w-1-y) []:=by
    rw [complement_value w b d m hb,by_,low_complement w y hy]
  have value:=add_value w a d (d+w) s x (2^w-1-y) v true (by omega) le_rfl (by omega) av bv
  simpa only [subRows,rows_append,BitStream.digit,if_true,v] using value

theorem sub_length (w a b d s : ℕ) : (subRows w a b d s).length=1+6*w := by
  simp only [subRows,List.length_append,complementRows,map_length,add_length]
  omega

#print axioms sub_value
end Paper7.NativeBinary
