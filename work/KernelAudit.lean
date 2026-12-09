import PoweredBinomialRatios

open PoweredBinomialRatios

#check @summand
#check @ratio
#check @summand_pos
#check @denominator_pos
#check @ratio_zero
#check @ratio_diagonal
#check @ratio_pos
#check @summand_sum_reverse
#check @ratio_factorization
#check @ratio_one
#check @summand_succ_ratio
#check @summand_pred_ratio
#check @summand_backward_product
#check @ratio_endpoint_upper_bound
#check @backwardFactor_nonneg
#check @backwardFactor_pos
#check @backwardFactor_mono_base
#check @backwardFactor_mono
#check @backwardFactor_endpoint
#check @backwardFactor_endpoint_lt_one
#check @backwardProduct_le_endpoint_pow
#check @finset_range_prod_le_pow
#check @geometric_sum_range
#check @geometric_sum_range_le
#check @backward_sum_le_geometric
#check @geometric_tsum_real
#check example_values

#print axioms summand_pos
#print axioms denominator_pos
#print axioms ratio_zero
#print axioms ratio_diagonal
#print axioms ratio_pos
#print axioms summand_sum_reverse
#print axioms ratio_factorization
#print axioms ratio_one
#print axioms summand_succ_ratio
#print axioms summand_pred_ratio
#print axioms summand_backward_product
#print axioms ratio_endpoint_upper_bound
#print axioms backwardFactor_nonneg
#print axioms backwardFactor_pos
#print axioms backwardFactor_mono_base
#print axioms backwardFactor_mono
#print axioms backwardFactor_endpoint
#print axioms backwardFactor_endpoint_lt_one
#print axioms backwardProduct_le_endpoint_pow
#print axioms finset_range_prod_le_pow
#print axioms geometric_sum_range
#print axioms geometric_sum_range_le
#print axioms backward_sum_le_geometric
#print axioms geometric_tsum_real
#print axioms example_values

example : ratio 2 1 5 0 = 1 /\ ratio 2 1 5 1 = 13 /\ ratio 2 1 5 2 = 21 /\
    ratio 2 1 5 3 = (113 : Real) / 10 /\ ratio 2 1 5 4 = (251 : Real) / 70 /\
    ratio 2 1 5 5 = 1 := example_values
